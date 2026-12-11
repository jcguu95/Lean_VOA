# LeanVOA: A Modular Library for VOA Research

This is a maintained fork of LeanVOA, providing definitions, constructions, and
formalized theorems about vertex operator algebras (VOAs). Its purpose is to
support new VOA research and formalization in Lean.

We organize the selected theory into nine separately importable areas, together
with their required support modules. Researchers can use an individual area or
import the complete maintained entry.

We will maintain documentation, fix issues, and update dependencies. Our medium-
and long-term goal is to contribute reusable parts of this library to
**TauCeti**.

## What the library provides

The nine maintained areas cover:

- Foundations and modules
- Zhu theory and contragredient modules
- Intertwining operators and logarithmic theory
- Tensor categories and characters
- Examples and constructions

For example, character-related tools can be imported through:

```lean
import VOA.Maintained.Characters
```

The complete maintained entry is:

```lean
import VOA.Maintained
```

Each area imports its required dependencies. Individual source modules can also
be imported directly.

## Getting started

With elan installed, obtain the Mathlib cache and build the area you need:

```sh
lake exe cache get
lake build +VOA.Maintained.Characters
```

To build the complete maintained entry:

```sh
lake build +VOA.Maintained
```

Lean and Mathlib versions are pinned in `lean-toolchain`, `lakefile.lean`, and
`lake-manifest.json` for reproducibility.

## Versions and verification

The current pins are:

- **Lean 4.37.0-rc1**
- **Mathlib `9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52`**

The mathematical source snapshot `5618b28804a3` was checked on 2026-12-10:

- Native compilation of all **4,570 maintained modules**, with exit code 0.
- An axiom-dependency audit of **223,562 declarations**, including
  **128,753 theorems**.
- No axiom dependencies beyond Lean's standard axioms:
  `propext`, `Classical.choice`, and `Quot.sound`.

This verification covers the nine maintained areas, their required support
modules, and the complete maintained entry. Other historical modules and
Moonshine extensions will be verified separately.

## Maintenance and upstream plans

- **Short term:** Improve API documentation and examples for researchers,
  maintain reproducible builds and axiom audits, and prepare the first
  foundational modules for contribution to TauCeti.
- **Medium term:** Align foundational definitions and interfaces with Mathlib
  and TauCeti, and prepare reusable modules as incremental upstream
  contributions.
- **Long term:** Gradually merge the maintained content into TauCeti, while
  continuing to use this fork as a working library for VOA research and
  upstream integration.

Issue reports, documentation improvements, and new formalized results useful
for VOA research are welcome.

## Acknowledgements and license

We thank **Fedor K. Popov** and **Leonardo Rastelli** for the original LeanVOA
work. This maintained fork builds on their formalization.

This project is licensed under **Apache-2.0**. See `LICENSE`.

## Geometric Conway–Norton extension

The default build also checks `VOA.Moonshine.MoonshineCNGeometry`. This extends the analytic Conway–Norton result to a holomorphic equivalence between the cusp compactification and the Riemann sphere, using the geometry bridge from [upstream PR #1](https://github.com/Fedor-Popov/Lean_VOA/pull/1). It uses TauCeti's standard Riemann-sphere structure and does not establish the separate identification of the VOA automorphism group with the Monster.

TauCeti is pinned to `0ad56898acd612932cd1b43df90a95bf37ea0ad9`; Lean and Mathlib retain the versions in `lean-toolchain` and `lake-manifest.json`. The original nine maintained VOA entry points remain available individually. Integration validation is in progress; the earlier verification counts describe the nine-area baseline.
