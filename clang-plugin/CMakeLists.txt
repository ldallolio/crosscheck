cmake_minimum_required(VERSION 3.22)
# C is enabled only because LLVMConfig.cmake runs C feature checks (FindLibEdit).
project(CrossCheck VERSION 0.1.0 LANGUAGES C CXX)

set(CMAKE_CXX_STANDARD 20)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)
set(CMAKE_POSITION_INDEPENDENT_CODE ON)
set(CMAKE_EXPORT_COMPILE_COMMANDS ON)
if(NOT CMAKE_BUILD_TYPE)
  set(CMAKE_BUILD_TYPE Release)
endif()

find_package(LLVM REQUIRED CONFIG)
find_package(Clang REQUIRED CONFIG)
# Z3 5.1 or newer: the system's, or, only if asked for, the tested version downloaded into the
# build folder. Older versions (Ubuntu 24.04's 4.8.12) are refused: several times slower, and some
# of their answers differ, so the tests' expected bounds do not hold with them.
option(CROSSCHECK_FETCH_Z3 "Download Z3 5.1.0 (Linux, 64-bit) instead of using an installed one" OFF)
if(CROSSCHECK_FETCH_Z3)
  if(CMAKE_SYSTEM_PROCESSOR STREQUAL "x86_64")
    set(_z3_path "34/de/30329041d9a2dda11308576a80b5db17060e4b03a7ba7f550437fb38dd6b/z3_solver-5.1.0.0-py3-none-manylinux_2_27_x86_64.whl")
    set(_z3_hash dfad9e309d7010b1ff6bdb33f21570a1603ef4727373221c7117a74448f0cfef)
  elseif(CMAKE_SYSTEM_PROCESSOR STREQUAL "aarch64")
    set(_z3_path "49/7db70c39fefde52eb5571ae709fa370260536439082d36b9ed1ab36bd1a0/z3_solver-5.1.0.0-py3-none-manylinux_2_38_aarch64.whl")
    set(_z3_hash 1dcfcccb4b027951d7adf267b5b236e7a67b8433cc358d802dcb0280151587bf)
  endif()
  if(NOT CMAKE_SYSTEM_NAME STREQUAL "Linux" OR NOT _z3_hash)
    message(FATAL_ERROR "CROSSCHECK_FETCH_Z3: no tested Z3 for ${CMAKE_SYSTEM_NAME} ${CMAKE_SYSTEM_PROCESSOR}; install Z3 instead")
  endif()
  set(_z3_dir "${CMAKE_BINARY_DIR}/z3-5.1.0")
  if(NOT EXISTS "${_z3_dir}/z3/include/z3++.h")
    # A Python wheel is a zip archive; nothing of it is run.
    file(DOWNLOAD "https://files.pythonhosted.org/packages/${_z3_path}" "${CMAKE_BINARY_DIR}/z3-5.1.0.zip"
      EXPECTED_HASH SHA256=${_z3_hash} TLS_VERIFY ON STATUS _z3_status)
    list(GET _z3_status 0 _z3_code)
    if(NOT _z3_code EQUAL 0)
      message(FATAL_ERROR "CROSSCHECK_FETCH_Z3: the download failed (${_z3_status})")
    endif()
    file(ARCHIVE_EXTRACT INPUT "${CMAKE_BINARY_DIR}/z3-5.1.0.zip" DESTINATION "${_z3_dir}" PATTERNS "z3/lib/*" "z3/include/*")
  endif()
  set(Z3_CXX_INCLUDE_DIRS "${_z3_dir}/z3/include")
  add_library(z3::libz3 SHARED IMPORTED GLOBAL)
  set_target_properties(z3::libz3 PROPERTIES
    IMPORTED_LOCATION "${_z3_dir}/z3/lib/libz3.so"
    INTERFACE_INCLUDE_DIRECTORIES "${Z3_CXX_INCLUDE_DIRS}")
  set(Z3_VERSION_STRING "5.1.0 (downloaded)")
  set(Z3_FOUND TRUE)
else()
  find_package(Z3 CONFIG QUIET)
endif()
if(NOT Z3_FOUND)
  # Some distributions (e.g. Ubuntu's libz3-dev) ship no CMake package file.
  find_path(Z3_CXX_INCLUDE_DIRS z3++.h PATH_SUFFIXES z3 REQUIRED)
  find_library(Z3_LIBRARY NAMES z3 REQUIRED)
  add_library(z3::libz3 UNKNOWN IMPORTED)
  set_target_properties(z3::libz3 PROPERTIES
    IMPORTED_LOCATION "${Z3_LIBRARY}"
    INTERFACE_INCLUDE_DIRECTORIES "${Z3_CXX_INCLUDE_DIRS}")
  set(Z3_VERSION_STRING "")
endif()
if(NOT CROSSCHECK_FETCH_Z3)
  # the version from the header (a CMake package file is not always installed)
  find_file(_z3_version_h z3_version.h PATHS ${Z3_CXX_INCLUDE_DIRS} NO_DEFAULT_PATH)
  if(_z3_version_h)
    file(STRINGS "${_z3_version_h}" _z3_v REGEX "#define Z3_(MAJOR_VERSION|MINOR_VERSION|BUILD_NUMBER)")
    string(REGEX REPLACE ".*Z3_MAJOR_VERSION +([0-9]+).*" "\\1" _z3_major "${_z3_v}")
    string(REGEX REPLACE ".*Z3_MINOR_VERSION +([0-9]+).*" "\\1" _z3_minor "${_z3_v}")
    string(REGEX REPLACE ".*Z3_BUILD_NUMBER +([0-9]+).*" "\\1" _z3_build "${_z3_v}")
    set(Z3_VERSION_STRING "${_z3_major}.${_z3_minor}.${_z3_build}")
  endif()
  if(NOT Z3_VERSION_STRING MATCHES "^[0-9]+\\.[0-9]+")
    message(FATAL_ERROR "Z3: the version of the installed Z3 is unknown; CrossCheck needs Z3 5.1 or newer "
                        "(-DCROSSCHECK_FETCH_Z3=ON downloads Z3 5.1.0)")
  endif()
  if(Z3_VERSION_STRING VERSION_LESS 5.1)
    message(FATAL_ERROR "Z3 ${Z3_VERSION_STRING} is too old: CrossCheck needs Z3 5.1 or newer "
                        "(-DCROSSCHECK_FETCH_Z3=ON downloads Z3 5.1.0)")
  endif()
  if(NOT Z3_VERSION_STRING VERSION_EQUAL 5.1.0)
    message(WARNING "Z3 ${Z3_VERSION_STRING}: the tests' bounds are those of Z3 5.1.0; a few may differ")
  endif()
endif()
message(STATUS "LLVM ${LLVM_PACKAGE_VERSION}, Z3 ${Z3_VERSION_STRING}")
if(LLVM_VERSION_MAJOR LESS 18)
  message(FATAL_ERROR "CrossCheck needs LLVM/Clang 18 or newer")
endif()

add_compile_options(-Wall -Wextra)

set(CMAKE_INSTALL_DOCDIR "share/doc/crosscheck" CACHE PATH "documentation (DATAROOTDIR/doc/crosscheck)")
include(GNUInstallDirs)
# Installed binaries keep the run paths of libraries outside the system directories (a conda
# environment, a private LLVM); for system libraries none is added.
set(CMAKE_INSTALL_RPATH_USE_LINK_PATH ON)

# HiGHS (MIT), a linear-programming solver for the search of polynomial potentials (large linear
# programs that Z3 solves too slowly). Required. An installed HiGHS is used if CMake finds one (a
# distribution's package; a version other than 1.16.1 may find other potentials, with a warning);
# otherwise HiGHS 1.16.1 is downloaded (checked by its SHA-256) and built as a static library.
# Without network: -DFETCHCONTENT_SOURCE_DIR_HIGHS=/path/to/HiGHS-1.16.1 (an unpacked copy).
set(CROSSCHECK_HIGHS_VERSION 1.16.1)
find_package(highs CONFIG QUIET)
if(highs_FOUND)
  set(_crosscheck_highs highs::highs)
  if(NOT highs_VERSION VERSION_EQUAL CROSSCHECK_HIGHS_VERSION)
    message(WARNING "HiGHS ${highs_VERSION} found; the figures were made with ${CROSSCHECK_HIGHS_VERSION}: "
                    "some polynomial bounds may differ")
  endif()
  message(STATUS "HiGHS ${highs_VERSION} (installed)")
else()
  include(FetchContent)
  FetchContent_Declare(highs
    URL https://github.com/ERGO-Code/HiGHS/archive/refs/tags/v1.16.1.tar.gz
    URL_HASH SHA256=91c2c1ff3e062590f37fbc3e8f37d4107bae6e663fab63e1093bb3d209266a3b
    DOWNLOAD_EXTRACT_TIMESTAMP TRUE)
  # only the library: no tests, examples, executable or compression; position-independent, for the
  # plugin module (normal variables, so that CrossCheck's own BUILD_TESTING is not touched)
  set(BUILD_TESTING OFF)
  set(BUILD_SHARED_LIBS OFF)
  set(CMAKE_POSITION_INDEPENDENT_CODE ON)
  # HiGHS's own options (no name shared with CrossCheck's), set in the cache, which HiGHS reads
  set(BUILD_EXAMPLES OFF CACHE BOOL "HiGHS: examples" FORCE)
  set(BUILD_CXX_EXE OFF CACHE BOOL "HiGHS: executable" FORCE)
  set(BUILD_SHARED_EXTRAS_LIB OFF CACHE BOOL "HiGHS: shared extras" FORCE)
  set(ZLIB OFF CACHE BOOL "HiGHS: compressed model files" FORCE)
  # LLVM's package has already looked for zlib; HiGHS would take its answer for its own
  set(_crosscheck_zlib_found "${ZLIB_FOUND}")
  set(ZLIB_FOUND OFF)
  FetchContent_MakeAvailable(highs)
  set(ZLIB_FOUND "${_crosscheck_zlib_found}")
  unset(BUILD_TESTING)
  unset(BUILD_SHARED_LIBS)
  set(_crosscheck_highs highs)
  message(STATUS "HiGHS ${CROSSCHECK_HIGHS_VERSION} (downloaded)")
endif()

# --- core: affine expressions and the SMT back-end (no Clang dependency) -----
add_library(crosscheck_core STATIC
  src/core/LinExpr.cpp
  src/core/Solver.cpp
  src/core/Cert.cpp
  src/core/SmallLp.cpp
  src/core/PotSynth.cpp
  src/core/GraphCert.cpp
  src/core/TightRun.cpp
  src/core/PolyCert.cpp
  src/core/BigLp.cpp)
target_include_directories(crosscheck_core PUBLIC src)
target_include_directories(crosscheck_core SYSTEM PRIVATE ${Z3_CXX_INCLUDE_DIRS})
target_link_libraries(crosscheck_core PUBLIC z3::libz3)
target_link_libraries(crosscheck_core PRIVATE ${_crosscheck_highs})

# --- analysis: the Clang AST walker -----------------------------------------
add_library(crosscheck_analysis STATIC
  src/analysis/Analyzer.cpp
  src/analysis/Consumer.cpp
  src/analysis/Export.cpp
  src/analysis/MiniC.cpp
  src/analysis/Report.cpp)
target_include_directories(crosscheck_analysis PUBLIC src)
target_include_directories(crosscheck_analysis SYSTEM PUBLIC ${LLVM_INCLUDE_DIRS} ${CLANG_INCLUDE_DIRS})
target_compile_definitions(crosscheck_analysis PUBLIC ${LLVM_DEFINITIONS})
if(NOT LLVM_ENABLE_RTTI)
  target_compile_options(crosscheck_analysis PUBLIC -fno-rtti)
endif()
target_link_libraries(crosscheck_analysis PUBLIC crosscheck_core)
target_compile_definitions(crosscheck_analysis PRIVATE CROSSCHECK_VERSION="${PROJECT_VERSION}")

# --- the compiler plugin: clang++ -fplugin=libCrossCheckPlugin.so ------------
# Clang symbols are resolved against the host compiler, so no Clang library is
# linked here.
add_library(CrossCheckPlugin MODULE src/plugin/Plugin.cpp)
target_link_libraries(CrossCheckPlugin PRIVATE crosscheck_analysis)
set_target_properties(CrossCheckPlugin PROPERTIES PREFIX "lib")

# --- the standalone tool: crosscheck-tool file.cpp -- <compiler flags> -------
find_program(CROSSCHECK_CLANGXX NAMES clang++ PATHS ${LLVM_TOOLS_BINARY_DIR} NO_DEFAULT_PATH)
if(NOT CROSSCHECK_CLANGXX)
  find_program(CROSSCHECK_CLANGXX NAMES clang++ REQUIRED)
endif()
execute_process(COMMAND ${CROSSCHECK_CLANGXX} -print-resource-dir
  OUTPUT_VARIABLE CROSSCHECK_RESOURCE_DIR OUTPUT_STRIP_TRAILING_WHITESPACE)

if(CLANG_LINK_CLANG_DYLIB OR TARGET clang-cpp)
  set(CROSSCHECK_CLANG_LIBS clang-cpp LLVM)
else()
  set(CROSSCHECK_CLANG_LIBS clangTooling clangFrontend clangAST clangBasic)
endif()

add_executable(crosscheck-tool src/tool/Main.cpp)
target_compile_definitions(crosscheck-tool PRIVATE
  CROSSCHECK_RESOURCE_DIR="${CROSSCHECK_RESOURCE_DIR}" CROSSCHECK_VERSION="${PROJECT_VERSION}")
target_link_libraries(crosscheck-tool PRIVATE crosscheck_analysis ${CROSSCHECK_CLANG_LIBS})

# --- installation -------------------------------------------------------------
# bin/crosscheck-tool, lib/crosscheck/libCrossCheckPlugin.so (clang -fplugin=...), the
# annotation header include/crosscheck/attributes.hpp, the user documentation.
install(TARGETS crosscheck-tool RUNTIME DESTINATION ${CMAKE_INSTALL_BINDIR})
install(TARGETS CrossCheckPlugin LIBRARY DESTINATION ${CMAKE_INSTALL_LIBDIR}/crosscheck)
if(CROSSCHECK_FETCH_Z3)  # the downloaded Z3 goes with the programs that use it
  install(FILES "${_z3_dir}/z3/lib/libz3.so.5.1" DESTINATION ${CMAKE_INSTALL_LIBDIR}/crosscheck)
  file(RELATIVE_PATH _z3_rel "/${CMAKE_INSTALL_BINDIR}" "/${CMAKE_INSTALL_LIBDIR}/crosscheck")
  set_target_properties(crosscheck-tool PROPERTIES INSTALL_RPATH "$ORIGIN/${_z3_rel}")
  set_target_properties(CrossCheckPlugin PROPERTIES INSTALL_RPATH "$ORIGIN")
endif()
install(DIRECTORY include/crosscheck DESTINATION ${CMAKE_INSTALL_INCLUDEDIR})
install(FILES README.md ../LICENSE ../docs/certificate-format.md ../docs/contracts.md
  DESTINATION ${CMAKE_INSTALL_DOCDIR})

# --- tests --------------------------------------------------------------------
# Extra flags for the Clang front-end in the tests, e.g. when Clang must be
# pointed at a particular libstdc++: --gcc-install-dir=/usr/lib/gcc/x86_64-linux-gnu/13
set(CROSSCHECK_CLANG_EXTRA_FLAGS "" CACHE STRING "Extra Clang flags used by the tests")
separate_arguments(CROSSCHECK_CLANG_EXTRA_FLAGS_LIST UNIX_COMMAND "${CROSSCHECK_CLANG_EXTRA_FLAGS}")
include(CTest)
if(BUILD_TESTING)
  find_package(GTest REQUIRED)
  include(GoogleTest)

  add_executable(core_test tests/core_test.cpp)
  target_link_libraries(core_test PRIVATE crosscheck_core GTest::gtest_main)
  gtest_discover_tests(core_test)

  add_executable(analyzer_test tests/analyzer_test.cpp tests/benchmarks_test.cpp tests/export_test.cpp)
  target_compile_definitions(analyzer_test PRIVATE
    CROSSCHECK_RESOURCE_DIR="${CROSSCHECK_RESOURCE_DIR}"
    CROSSCHECK_CLANG_EXTRA_FLAGS="${CROSSCHECK_CLANG_EXTRA_FLAGS}"
    CROSSCHECK_INCLUDE_DIR="${CMAKE_CURRENT_SOURCE_DIR}/include"
    CROSSCHECK_BENCHMARK_DIR="${CMAKE_CURRENT_SOURCE_DIR}/../benchmarks")
  target_include_directories(analyzer_test PRIVATE src tests)
  target_link_libraries(analyzer_test PRIVATE crosscheck_analysis ${CROSSCHECK_CLANG_LIBS}
    GTest::gtest_main)
  gtest_discover_tests(analyzer_test DISCOVERY_TIMEOUT 120)

  # End-to-end: the plugin loaded into the compiler itself.
  set(BENCH ${CMAKE_CURRENT_SOURCE_DIR}/../benchmarks)
  set(PLUGIN_FLAGS -std=c++20 -fsyntax-only -I${CMAKE_CURRENT_SOURCE_DIR}/include
      -fplugin=$<TARGET_FILE:CrossCheckPlugin> ${CROSSCHECK_CLANG_EXTRA_FLAGS_LIST})
  foreach(name fir_filter pid_controller divide_and_conquer can_frame_decoder
               ring_buffer_isr crc_table motor_ramp)
    add_test(NAME plugin_accepts_${name}
      COMMAND ${CROSSCHECK_CLANGXX} ${PLUGIN_FLAGS} ${BENCH}/${name}.cpp)
  endforeach()
  # Flow facts (FFX, AIS, AIS2) and SARIF read back; SARIF validated against its schema
  # when -DCROSSCHECK_SARIF_SCHEMA=<sarif-schema-2.1.0.json> is given.
  find_package(Python3 COMPONENTS Interpreter)
  set(CROSSCHECK_SARIF_SCHEMA "" CACHE FILEPATH "SARIF 2.1.0 JSON schema (optional)")
  if(Python3_FOUND)
    set(SCHEMA_ARG)
    if(CROSSCHECK_SARIF_SCHEMA)
      set(SCHEMA_ARG --sarif-schema ${CROSSCHECK_SARIF_SCHEMA})
    endif()
    add_test(NAME exports_read_back
      COMMAND ${Python3_EXECUTABLE} ${CMAKE_CURRENT_SOURCE_DIR}/tests/check_exports.py
        $<TARGET_FILE:crosscheck-tool> ${BENCH} ${CMAKE_CURRENT_SOURCE_DIR}/include ${SCHEMA_ARG}
        -- ${CROSSCHECK_CLANG_EXTRA_FLAGS_LIST})
    add_test(NAME c_annotations
      COMMAND ${CMAKE_CURRENT_SOURCE_DIR}/tests/check_c.sh $<TARGET_FILE:crosscheck-tool>
        ${CMAKE_CURRENT_SOURCE_DIR}/tests/c/annotations.c ${CMAKE_CURRENT_SOURCE_DIR}/include
        ${CROSSCHECK_CLANG_EXTRA_FLAGS_LIST})
    add_test(NAME bounds_equal_baseline
      COMMAND ${CMAKE_CURRENT_SOURCE_DIR}/tests/check_baseline.sh $<TARGET_FILE:crosscheck-tool>
        ${BENCH} ${CMAKE_CURRENT_SOURCE_DIR}/include ${Python3_EXECUTABLE} ${CROSSCHECK_CLANG_EXTRA_FLAGS_LIST})
  endif()
  # Certificates checked by the verified Lean checker (formalization/: lake build crosscheck-check).
  set(CROSSCHECK_CHECKER "" CACHE FILEPATH "Path to the crosscheck-check executable (optional)")
  if(CROSSCHECK_CHECKER)
    add_test(NAME pot_certificates_accepted
      COMMAND ${CMAKE_CURRENT_SOURCE_DIR}/tests/check_pot.sh $<TARGET_FILE:core_test> ${CROSSCHECK_CHECKER})
    add_test(NAME certificates_accepted_by_lean_checker
      COMMAND ${CMAKE_CURRENT_SOURCE_DIR}/tests/check_certificates.sh $<TARGET_FILE:crosscheck-tool>
        ${CROSSCHECK_CHECKER} "${BENCH}:${CMAKE_CURRENT_SOURCE_DIR}/tests/certificates" ${CMAKE_CURRENT_SOURCE_DIR}/include ${CROSSCHECK_CLANG_EXTRA_FLAGS_LIST})
    # every kind of certificate of the examples, generated and checked, the graph ones in parallel (one
    # after the other the script took 53 to 60 minutes on CI's four cores)
    set_tests_properties(certificates_accepted_by_lean_checker PROPERTIES TIMEOUT 5400)
    if(Python3_FOUND)
      add_test(NAME minic_sources_validated
        COMMAND ${Python3_EXECUTABLE} ${CMAKE_CURRENT_SOURCE_DIR}/tests/check_minic.py
          $<TARGET_FILE:crosscheck-tool> ${CROSSCHECK_CHECKER} ${CMAKE_CURRENT_SOURCE_DIR}/tests/c/minic.c
          ${CMAKE_CURRENT_SOURCE_DIR}/include ${CROSSCHECK_CLANG_EXTRA_FLAGS_LIST})
      # Time budgets checked after compilation on a Cortex-M0 binary
      # (scripts/crosscheck_link.py), if the compiler can target ARMv6-M.
      find_program(CROSSCHECK_CLANG_FOR_M0 NAMES clang clang-18)
      if(CROSSCHECK_CLANG_FOR_M0)
        add_test(NAME time_budgets_after_compilation
          COMMAND ${Python3_EXECUTABLE} ${CMAKE_CURRENT_SOURCE_DIR}/tests/check_time_budget.py
            $<TARGET_FILE:crosscheck-tool> ${CROSSCHECK_CLANG_FOR_M0} ${CMAKE_CURRENT_SOURCE_DIR}/include
            ${CROSSCHECK_CLANG_EXTRA_FLAGS_LIST})
      endif()
      # Random loop programs: no derived loop bound below an executed count, and every
      # certificate emitted for them accepted (tests/fuzz_bounds.py; fixed seed).
      add_test(NAME random_loops_bounds_hold
        COMMAND ${Python3_EXECUTABLE} ${CMAKE_CURRENT_SOURCE_DIR}/tests/fuzz_bounds.py
          $<TARGET_FILE:crosscheck-tool> ${CMAKE_CURRENT_SOURCE_DIR}/include
          --checker ${CROSSCHECK_CHECKER} --cxx ${CMAKE_CXX_COMPILER} --files 3 --seed 1
          -- ${CROSSCHECK_CLANG_EXTRA_FLAGS_LIST})
      add_test(NAME random_loops_narrow_types
        COMMAND ${Python3_EXECUTABLE} ${CMAKE_CURRENT_SOURCE_DIR}/tests/fuzz_bounds.py
          $<TARGET_FILE:crosscheck-tool> ${CMAKE_CURRENT_SOURCE_DIR}/include
          --checker ${CROSSCHECK_CHECKER} --cxx ${CMAKE_CXX_COMPILER} --files 3 --seed 2 --narrow
          -- ${CROSSCHECK_CLANG_EXTRA_FLAGS_LIST})
      add_test(NAME random_loops_updates_inside
        COMMAND ${Python3_EXECUTABLE} ${CMAKE_CURRENT_SOURCE_DIR}/tests/fuzz_bounds.py
          $<TARGET_FILE:crosscheck-tool> ${CMAKE_CURRENT_SOURCE_DIR}/include
          --checker ${CROSSCHECK_CHECKER} --cxx ${CMAKE_CXX_COMPILER} --files 3 --seed 3 --updates
          -- ${CROSSCHECK_CLANG_EXTRA_FLAGS_LIST})
      # (seeds whose searches are short: on some random programs they take minutes)
      foreach(seed 209 219)
        add_test(NAME random_loops_do_and_skipped_calls_${seed}
          COMMAND ${Python3_EXECUTABLE} ${CMAKE_CURRENT_SOURCE_DIR}/tests/fuzz_bounds.py
            $<TARGET_FILE:crosscheck-tool> ${CMAKE_CURRENT_SOURCE_DIR}/include
            --checker ${CROSSCHECK_CHECKER} --cxx ${CMAKE_CXX_COMPILER} --files 1 --functions 3 --seed ${seed} --jumps
            -- ${CROSSCHECK_CLANG_EXTRA_FLAGS_LIST})
      endforeach()
      add_test(NAME random_loops_changing_memory
        COMMAND ${Python3_EXECUTABLE} ${CMAKE_CURRENT_SOURCE_DIR}/tests/fuzz_bounds.py
          $<TARGET_FILE:crosscheck-tool> ${CMAKE_CURRENT_SOURCE_DIR}/include
          --checker ${CROSSCHECK_CHECKER} --cxx ${CMAKE_CXX_COMPILER} --files 3 --seed 10 --memory --narrow
          -- ${CROSSCHECK_CLANG_EXTRA_FLAGS_LIST})
      # Mutated certificates: rejected by the checker, or still true when run by an
      # independent interpreter (formalization/test/mutate_certificates.py).
      add_test(NAME checker_mutants_rejected_or_sound
        COMMAND ${Python3_EXECUTABLE}
          ${CMAKE_CURRENT_SOURCE_DIR}/../formalization/test/mutate_certificates.py
          ${CROSSCHECK_CHECKER}
          ${CMAKE_CURRENT_SOURCE_DIR}/../formalization/test/certificates/program.json
          ${CMAKE_CURRENT_SOURCE_DIR}/../formalization/test/certificates/triangular.json
          ${CMAKE_CURRENT_SOURCE_DIR}/../formalization/test/certificates/products.json
          ${CMAKE_CURRENT_SOURCE_DIR}/../formalization/test/certificates/assume.json
          ${CMAKE_CURRENT_SOURCE_DIR}/../formalization/test/certificates/calls.json
          ${CMAKE_CURRENT_SOURCE_DIR}/../formalization/test/certificates/disequality.json
          ${CMAKE_CURRENT_SOURCE_DIR}/../formalization/test/certificates/conjunction.json
          --mutants 150)
    endif()
  endif()
  # The installed tree: installed into a scratch prefix, the installed tool and plugin run on
  # an example with the installed header.
  add_test(NAME install_tree_works
    COMMAND ${CMAKE_COMMAND} -DBUILD_DIR=${CMAKE_BINARY_DIR} -DPREFIX=${CMAKE_BINARY_DIR}/install-test
      -DBINDIR=${CMAKE_INSTALL_BINDIR} -DLIBDIR=${CMAKE_INSTALL_LIBDIR}
      -DINCLUDEDIR=${CMAKE_INSTALL_INCLUDEDIR} -DDOCDIR=${CMAKE_INSTALL_DOCDIR}
      -DEXAMPLE=${BENCH}/fir_filter.cpp -DCLANGXX=${CROSSCHECK_CLANGXX}
      "-DEXTRA=${CROSSCHECK_CLANG_EXTRA_FLAGS}" -P ${CMAKE_CURRENT_SOURCE_DIR}/tests/check_install.cmake)
  foreach(name rejected_allocation rejected_unbounded_loop rejected_deadline)
    add_test(NAME plugin_rejects_${name}
      COMMAND ${CROSSCHECK_CLANGXX} ${PLUGIN_FLAGS} ${BENCH}/${name}.cpp)
    set_tests_properties(plugin_rejects_${name} PROPERTIES WILL_FAIL TRUE)
  endforeach()
endif()
