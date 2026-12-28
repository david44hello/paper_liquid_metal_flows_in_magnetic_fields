# Magnetic Fields Enforce a Drag Floor for Every Shape Moving Along Them Through Liquid Metal

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/SVFLQ.LWVST  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25701223  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25701222

## Abstract

Liquid metals flow through magnetic fields in fusion blankets, in metallurgy, and in laboratory models of planetary cores. We prove bounds for such flows in three dimensions and at finite field strength, without asymptotic expansions, for the inductionless equations. A rigid body of any shape and conductivity that moves with speed $`U`$ along a uniform field $`B_0`$ through an unbounded liquid meets a drag of at least $`2\sqrt{\mu\sigma}\,B_0UA_{\max}`$ at every Reynolds number, provided that the flow obeys the mechanical energy inequality. Here $`\mu`$ and $`\sigma`$ are the viscosity and the conductivity of the liquid, $`A_{\max}`$ is the largest cross-section of the body perpendicular to the field, and the constant $`2`$ is the known strong-field limit for a sphere in creeping flow. The proof rests on an exact variational principle for the electric current. We also prove four more groups of bounds. (1) In Rayleigh–Bénard convection at infinite Prandtl number, with no-slip or stress-free plates of any passive conductivity, a vertical field limits the heat transport to $`\mathrm{Nu}\le\max(1,(2/15^{1/3})\,\mathrm{Ra}^{2/3}Q^{-1/2})`$, where $`Q`$ is the Chandrasekhar number, and a field at angle $`\theta<\pi/2`$ to the vertical limits it to $`\mathrm{Nu}-1\le(\sqrt2/\pi^{5/2})\,\mathrm{Ra}\,(Q\cos^2\theta)^{-3/4}`$. For stress-free plates, a vertical field, and zero mean horizontal momentum, a bound of the first form with a larger constant holds at every finite Prandtl number above a multiple of $`\mathrm{Ra}\,Q^{-1/4}`$ that depends on the periodic box. (2) The head loss of a duct flow, laminar or turbulent, times its flux is at least the smallest Stokes–MHD dissipation with the same flux and end conditions. Where a duct enters a magnetic field, in the usual model of a fringing field with straight field lines, the loss grows at least like $`\mathrm{Ha}^{3/2}`$ for insulating walls and like $`\mathrm{Ha}^2`$ for conducting side walls, where $`\mathrm{Ha}`$ is the Hartmann number. Above an explicit Hartmann number, steady Hunt flow must form side-wall jets that exceed the mean speed by a factor of order at least $`\mathrm{Ha}^{1/2}`$. (3) In an insulating Hartmann channel, the turbulent friction factor lies between the laminar one and the laminar one plus an explicit excess, which vanishes below an explicit Reynolds number that grows like $`2.045\,\mathrm{Ha}`$. (4) The dissipation rate bounds the vertical velocity in a periodic layer and, between insulating no-slip walls, the departure from two-dimensional flow, with factors that decrease like $`1/\mathrm{Ha}`$. We compare the bounds with published simulations and with $`135`$ simulations of our own, and set them beside experimental data.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_liquid_metal_flows_in_magnetic_fields/tree/main/lean

**Partial formalization — Theorems 1–5 remain unproved in their full paper form.** Lean 4 (`v4.37.1`) checked `46` proofs in `lean/LiquidMetalMHD/Paper/Statements.lean` against the declarations in `lean/RegistryChallenge.lean` drawn from Remark 1.1, Lemma 2.1, and Theorems 1–5 of version 1 (`19` standalone Hilbert-space, measure-theoretic, algebraic, calculus, ODE, or explicit arithmetic declarations and `27` conditional reductions that assume explicit typed hypotheses, including governing 3D inductionless MHD balances and intermediate 3D PDE, variational, modal, and boundary-layer steps of this paper's own proof). These `46` compared declarations use only Lean's three standard axioms, with no custom Lean axioms, checked via `lake comparator` and independently verified with `nanoda`. None of the five full PDE results is proved in Lean.

The [Lean README](lean/README.md) details every standalone declaration, conditional hypothesis, and verification command. The [claim map](lean/CLAIM_MAP.tsv) and [proof guide](lean/WHAT_TO_READ.md) index the individual declarations.

Theorem numbers as in version 1 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_liquid_metal_flows_in_magnetic_fields/

## Contents

- `paper/liquid_metal_flows_in_magnetic_fields_v1.pdf`: the paper (v1, 46 pages).
- `paper/liquid_metal_flows_in_magnetic_fields_v1.tex`: its LaTeX source.
- `paper/fig1_rbmc_bounds.pdf, paper/fig2_duct_hunt_fringing.pdf, paper/fig3_hartmann_turbulence_2d.pdf, paper/fig4_obstacle_drag_rotation.pdf`: the figures.
- `lean/`: the partial Lean 4 formalization.
- `LICENSE`: rights notice for the Lean files and documentation.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 files and repository documentation (`lean/` and root documentation): Copyright (C) Dave Goel 2026–now. All rights reserved (see [LICENSE](LICENSE)). Mathlib and Lean are separate dependencies under their own licenses.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 00:55:40 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981916** (`2026-12-28 01:32:16 UTC`)
- **`v1-lean`** — [`timestamps/v1-lean/TIMESTAMP_PROOF.md`](timestamps/v1-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1-lean/SHA256SUMS.txt`](timestamps/v1-lean/SHA256SUMS.txt) (23 files: lean/) | RFC 3161 (DigiCert): `2026-12-28 03:18:05 UTC` (verified) | Bitcoin (OpenTimestamps): Pending confirmation (submitted `2026-12-28 03:18 UTC`)
- **`v1-lean-2`** — [`timestamps/v1-lean-2/TIMESTAMP_PROOF.md`](timestamps/v1-lean-2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1-lean-2/SHA256SUMS.txt`](timestamps/v1-lean-2/SHA256SUMS.txt) (23 files: `lean/`) | RFC 3161 (DigiCert): `2026-12-28 05:56:07 UTC` (verified) | Bitcoin (OpenTimestamps): submitted (calendar confirmation pending)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
