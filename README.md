<div align="center">
  <a href="https://tai-e.pascal-lab.net/">
    <img src="https://tai-e.pascal-lab.net/o-tai-e.webp" height="140">
  </a>
</div>

# NJU Static Program Analysis — Tai-e Assignments

> Complete, tested implementations of all 8 programming assignments of
> **Nanjing University's "Static Program Analysis"** course, built on the
> **[Tai-e](https://tai-e.pascal-lab.net/)** analysis framework (Java) — part of a
> [csdiy.wiki](https://csdiy.wiki/) full-catalog build.

![status](https://img.shields.io/badge/status-complete-brightgreen)
![language](https://img.shields.io/badge/Java-17-informational)
![tests](https://img.shields.io/badge/tests-65%2F65%20passing-brightgreen)
![license](https://img.shields.io/badge/license-MIT-blue)

## Overview

Static Program Analysis (南京大学《软件分析》, by Tian Tan and Yue Li) teaches the theory
and engineering of data-flow analysis, inter-procedural analysis, pointer analysis, and
taint analysis. The course ships 8 programming assignments implemented against **Tai-e**, a
real Java static-analysis framework: each assignment fills in the analysis core, then runs a
JUnit harness that compares the analysis output against expected `.txt` oracles.

This repository contains my implementation of the "finish me" analysis code for every
assignment (the Tai-e framework itself is the upstream import skeleton). Every assignment
builds and passes its full provided test suite.

## Results (measured on Windows x64, CPU-only, Temurin JDK 17 + Gradle 8.5)

All 65 provided JUnit test cases pass. Raw JUnit XML reports are in
[`results/junit/`](results/junit) and a summary in
[`results/test-summary.txt`](results/test-summary.txt).

| Assignment | What it does | Result (measured) |
|---|---|---|
| **A1** Live Variable Analysis + iterative solver | Backward may-analysis; generic worklist/iterative dataflow solver | `LiveVarTest` **6/6** |
| **A2** Constant Propagation + worklist solver | Full lattice (UNDEF/const/NAC), integer expression evaluation | `CPTest` **7/7** |
| **A3** Dead Code Detection | Unreachable code + unreachable branches + dead assignments over CFG | `DeadCodeTest` **5/5** |
| **A4** CHA call graph + inter-procedural constant propagation | Class-hierarchy-analysis call graph; ICFG worklist solver with call/return edge transfers | `CHATest` **4/4**, `InterCPTest` **4/4** |
| **A5** Context-insensitive pointer analysis | Andersen-style, on-the-fly PFG + call-graph construction | `CIPTATest` **10/10** |
| **A6** Context-sensitive pointer analysis | CS Andersen analysis + 1/2-call-site, 1/2-object, 1/2-type context selectors | `CSPTATest` **13/13** |
| **A7** Alias-aware inter-procedural constant propagation | Uses pointer-analysis aliases to propagate values through fields/arrays | `InterCPAliasTest` **9/9** |
| **A8** Taint Analysis | Sources/sinks/taint-transfers layered on the CS pointer analysis | `TaintTest` **7/7** |
| **TOTAL** | | **65/65** |

## Implemented assignments

- [x] **A1** — `LiveVariableAnalysis` + `IterativeSolver`/`Solver`
- [x] **A2** — `constprop/ConstantPropagation` (meet, transfer, expression evaluation)
- [x] **A3** — `DeadCodeDetection` (control-flow unreachability + dead assignments)
- [x] **A4** — `callgraph/CHABuilder`, `inter/InterSolver`, `inter/InterConstantPropagation`
- [x] **A5** — `pta/ci/Solver` (context-insensitive pointer analysis)
- [x] **A6** — `pta/cs/Solver` + six `core/cs/selector/*` context selectors
- [x] **A7** — alias-aware `inter/InterConstantPropagation` + `inter/InterSolver`
- [x] **A8** — `plugin/taint/TaintAnalysiss` + taint-wired `pta/cs/Solver`

## Project structure

```
nju-software-analysis/
├── A1/ .. A8/          # one Tai-e assignment each: A<n>/tai-e/ (Gradle project)
│   └── tai-e/
│       ├── src/main/java/pascal/taie/...   # analysis code (implemented here)
│       ├── src/test/...                    # provided JUnit harness + oracles
│       ├── lib/tai-e-assignment.jar        # per-assignment framework classes
│       └── build.gradle.kts, gradlew, ...
├── lib/                # shared framework deps (dependencies.jar; rt.jar fetched on demand)
├── results/            # measured test evidence (summary + JUnit XML)
├── LICENSE             # MIT (covers the implementation code in this repo)
├── COPYING, COPYING.LESSER   # LGPL notices of the upstream Tai-e framework
└── README.md
```

## How to run

Requires a **JDK 17** (Tai-e's Soot/ASM frontend cannot read class files newer than Java 17,
because analyses run with `-pp`, i.e. against the running JVM's JDK classes).

```bash
# Point the Gradle toolchain at a local JDK 17 (edit A<n>/tai-e/gradle.properties
# so org.gradle.java.installations.paths includes your JDK 17 path), then:

cd A1/tai-e && ./gradlew test        # run one assignment's test suite
# ...repeat for A2 .. A8

# rt.jar (the bundled Java 8 runtime for the `-java 8` CLI fallback) is gitignored;
# the verified build uses the JDK 17 toolchain with `-pp` and does not need it.
```

Each `./gradlew test` compiles the analysis and runs the provided JUnit cases, which invoke
Tai-e and diff the analysis output against the expected `*-expected.txt` oracles.

## Verification

Every assignment was built and tested with the command above; the captured JUnit XML reports
(pass/fail counts per test case) are committed under [`results/junit/`](results/junit), and
[`results/test-summary.txt`](results/test-summary.txt) aggregates them to **65/65 passing**.
The numbers in the results table above are read directly from those reports.

## Tech stack

Java 17, Gradle 8.5, JUnit 4.13, and the Tai-e static-analysis framework (Soot-based Java
frontend, IR, CFG/ICFG, call-graph and pointer-analysis infrastructure).

## Key ideas / what I learned

- **Monotone data-flow frameworks:** lattices, meet operators, transfer functions, and the
  duality between the iterative and worklist solvers (A1–A2).
- **From intra- to inter-procedural:** building call graphs by CHA and lifting an analysis
  onto the ICFG with distinct normal / call / call-to-return / return edge transfers (A4).
- **Pointer analysis:** Andersen-style inclusion constraints solved on-the-fly with a pointer
  flow graph and simultaneous call-graph construction (A5), and how **context sensitivity**
  (call-site / object / type, k = 1,2) trades precision for cost (A6).
- **Aliasing meets values:** using points-to results to soundly propagate constants through
  heap loads/stores, including the array index-alias rule (A7).
- **Taint analysis** as a pointer-analysis client: modeling sources, sinks, and taint transfers
  as extra objects/edges in the same fixpoint (A8).

## Credits & license

Based on the programming assignments of **"Static Program Analysis"** by **Tian Tan and
Yue Li at Nanjing University**, delivered on the **[Tai-e](https://tai-e.pascal-lab.net/)**
framework ([assignment repo](https://github.com/pascal-lab/Tai-e-assignments)). The Tai-e
framework and assignment scaffolding are the property of their original authors and are
distributed under the LGPL (see `COPYING`/`COPYING.LESSER`). This repository is an independent
educational implementation; only the analysis code I wrote (the "finish me" portions) is
released under the [MIT License](LICENSE).
