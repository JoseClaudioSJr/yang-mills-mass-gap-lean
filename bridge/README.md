# `bridge/`: the conditional "seed ⇒ mass gap" bridge (Lean 4)

This folder is a self-contained Lake package with the formal sources behind the ✅ rows of
[`docs/STATUS.md`](../docs/STATUS.md). **It does not prove the mass gap.** Its main theorems are
*conditional*: they assume the seed inequality, which is open (see
[`docs/SEED_CHALLENGE.md`](../docs/SEED_CHALLENGE.md)).

The work was produced with heavy assistance from AI tools (Claude and GPT), under human direction
and independent auditing. Everything here is meant to be re-checked by machine.

## Contents

| Library | What it contains |
|---|---|
| `MassGapBridge` (45 modules) | Downstream interface to the upstream construction: transfer kernel, gauge projection, OS/thermal/replica machinery. |
| `Corridor` (48 modules, namespace `YangMillsMassGap`) | Lattice corridor: SU(2) Wilson setup, reflection positivity, spectral lemmas, the E8 amplification machine. |
| `SeedBridge` (58 modules) | The HB-095…HB-114 chain ending in the bridge theorems, plus PURE-1/2/3 (seed ⇒ electric/neutral targets via physical sectors). |

## Main statements

- `HB114.bridge_of_realizes`: for a run realizing the upstream contract and given seed data, there
  are a refinement and a continuum limit with `HasEnergyGapAt` and `HasMassGapAt` at `gapTarget ℓ`.
- `HB114.bridge_of_SeedG`: the same statement starting from the seed hypothesis `SeedG g`.
- `Pure1.rect_seed_to_4L`, `Pure3.wilson_S1_S2_sectors`: `D_ret(L) ≤ 0.008` implies the
  electric and neutral targets at scale `4L`.

Known caveats:
- The gap is for the selected phase. Vacuum uniqueness beyond a phase is not proved.
- Non-triviality of the limit is not proved here.

## Dependencies (pinned)

- Lean `v4.32.0` (`lean-toolchain`).
- Upstream construction: `yang-mills-group/OpenAI-YM-20261104` at commit
  `c1bb5a5566b2bad9d593980d470439f815895317`, subdirectory `lean/` (Apache-2.0). It is **not
  copied** here and no upstream file is modified.
- Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`.

## Building

```sh
cd bridge
lake exe cache get      # Mathlib cache
lake build              # also builds the upstream construction (several hours)
lake env lean scripts/CheckAxioms.lean
```

Expected axioms for every listed theorem: `propext`, `Classical.choice`, `Quot.sound`.

## Verification record

See [`VERIFICATION.md`](VERIFICATION.md). It records how these exact files were compiled and
what remains unchecked (for instance, a from-scratch `lake build` of this package on a clean machine).

## Provenance

`provenance.json` maps every module to the working file it was copied from. Module contents are
byte-identical copies of the audited working versions.
