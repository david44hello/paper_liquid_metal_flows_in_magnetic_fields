# Cryptographic Timestamp Proof — v1-lean

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `v1-lean`
- **Proof Package Generated:** `2026-12-28 03:18:11 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `1b8ada1d529193f3d7fe14007df51fc32e147d2365ad5bfe0effe6c27348b6ed`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-28 03:18:05 UTC** (signed by DigiCert, serial `0x18D8C735375BCE04417246616791B800`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-28 03:18 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `lean/.gitignore` | 13 | `6dab0068c7b2ddcba335714830ca4609c63f7150caec0135600c68006ca08526` |
| `lean/CLAIM_MAP.tsv` | 14,257 | `69e997ddc1c7d883d6096d5d6fc0887031c36580a03103772ffd48d2947185fe` |
| `lean/LiquidMetalMHD/Defs.lean` | 26,492 | `acb86812dd615047fb3711a8294c0f52f12917440320c6e289298ea5db8fb2c8` |
| `lean/LiquidMetalMHD/Paper/Statements.lean` | 30,143 | `0f957e1fca4c4050af89a5fa7c31ad21ba10cba54e69077d24815b8f2d68f515` |
| `lean/LiquidMetalMHD/Proofs/AnalyticFoundations.lean` | 45,685 | `582171f0ad4cecdf314b8d7e07d8df4b65cb6997f0358931c18bb43d6a9d9b88` |
| `lean/LiquidMetalMHD/Proofs/Lemma21PrimalDual.lean` | 18,641 | `6bbab8380fde096abceb00ec286a35a37fae9bedc5142aa12bfc7fde2a0d2b9d` |
| `lean/LiquidMetalMHD/Proofs/Theorem1RBMC.lean` | 80,850 | `749abde47620c01157ecc62f30224a0714f1b637e2ee36b433859449a96314ea` |
| `lean/LiquidMetalMHD/Proofs/Theorem2Duct.lean` | 33,780 | `53c72ced33cbb0905809bec5818863e4c05dbc4b02861d9aeaf37c13a0ad4e43` |
| `lean/LiquidMetalMHD/Proofs/Theorem3Friction.lean` | 51,248 | `5f27a79ebbb4326ea2ee5a4375527bfd163bb70fe297d05707777bda2c0c7cdc` |
| `lean/LiquidMetalMHD/Proofs/Theorem4TwoD.lean` | 54,769 | `db8a21a527bd8c37d1840af264f316b7e3b55f020e94d92d138c7bd5106f3ef1` |
| `lean/LiquidMetalMHD/Proofs/Theorem5Obstacle.lean` | 38,844 | `94a1f0fa8a97c7d916e184972d1d0968162dd2d2e45213a896b47f3f8590dd28` |
| `lean/LiquidMetalMHD/Witnesses.lean` | 20,377 | `e2a196a40aa7d7dd045fe1f7201fc48fa4a99659366b79a5e23fd565a9ff53a6` |
| `lean/LiquidMetalMHD.lean` | 847 | `6e4fc6b53a6072b14bf21a2c2e881e7a2a3ce6894d56657b7381c65e8d7a963d` |
| `lean/PrintAxioms.lean` | 3,495 | `2a9603d907624341b65d6f68ef69d10ca54afda95fb1fddb665813646f3514a8` |
| `lean/README.md` | 20,409 | `a744237ac0e83cc1c440d169c25acf17bb7ff99606c9c488ff7b6558b274679d` |
| `lean/RegistryChallenge.lean` | 53,433 | `423d05f0f55a1dc7c09b54bad116954a96a69d8c411ba85560e1f5d75824b4a3` |
| `lean/RegistrySolution.lean` | 239 | `2146e5950077abdc52973d0bb1bb02a42c8ebaa11f816cfd52796f47eb91005f` |
| `lean/WHAT_TO_READ.md` | 14,829 | `7b0aedf32e8defd5fd9032dc194f7949f280164fe7ba86ad3e8671eae1f06f24` |
| `lean/comparator.json` | 1,684 | `5aec74ab9fc689a0555697955bcf89bfe0a80d1178ce00d4692e3bdde54f356a` |
| `lean/formalization.yaml` | 19,053 | `056b67a966a83848205a90cee90ee9e5f356eacd6f9f486ac6bb3217229e0cbf` |
| `lean/lake-manifest.json` | 3,207 | `271438015a45f2fbd1dbf5f6d6cd409a09eb5e40b837fbc64a9a69c1c4458785` |
| `lean/lakefile.toml` | 416 | `c4b7666859c8430c97b231b3e5887c8dcdf2a879b9b8587793fb761668222618` |
| `lean/lean-toolchain` | 25 | `8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `1b8ada1d529193f3d7fe14007df51fc32e147d2365ad5bfe0effe6c27348b6ed`) at **`2026-12-28 03:18:05 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `1b8ada1d529193f3d7fe14007df51fc32e147d2365ad5bfe0effe6c27348b6ed`) — **Pending Bitcoin confirmation — submitted 2026-12-28 03:18 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **GitHub:** https://github.com/david44hello/paper_liquid_metal_flows_in_magnetic_fields
- **Wayback Machine** (`https://github.com/david44hello/paper_liquid_metal_flows_in_magnetic_fields`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_liquid_metal_flows_in_magnetic_fields`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_liquid_metal_flows_in_magnetic_fields (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
