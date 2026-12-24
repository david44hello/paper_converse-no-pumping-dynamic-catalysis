# Cryptographic Timestamp Proof — paper_converse-no-pumping-dynamic-catalysis (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_converse-no-pumping-dynamic-catalysis (v4)`
- **Proof Package Generated:** `2026-12-24 05:18:31 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `1212d44b9cd9100ce30cebd4dc435ba3dc4343de62aac1f01986c5b37cdac318`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 05:18:25 UTC** (signed by DigiCert, serial `0x9126030CF5E328729347A421D1D0CC11`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 05:18 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `converse_no_pumping_dynamic_catalysis_v4.pdf` | 669,940 | `7f53103d3d319d13070fd12c02f394dc18dfd188d489fade9df51959ffc7e758` |
| `converse_no_pumping_dynamic_catalysis_v4.tex` | 110,415 | `47dd819f9364fb3ecd58089711576971d17cff9d11026eae4968fd33dff6e728` |
| `converse_no_pumping_dynamic_catalysis_v4_source.zip` | 39,536 | `9d2a97af73e99bacd89fa38a00d9ec7e5ad6ef7a4dc00700dbf5b3d919b9cf47` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `1212d44b9cd9100ce30cebd4dc435ba3dc4343de62aac1f01986c5b37cdac318`) at **`2026-12-24 05:18:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `converse_no_pumping_dynamic_catalysis_v4.pdf.tsr` certifies `converse_no_pumping_dynamic_catalysis_v4.pdf` (SHA-256 `7f53103d3d319d13070fd12c02f394dc18dfd188d489fade9df51959ffc7e758`) at **`2026-12-24 05:18:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `1212d44b9cd9100ce30cebd4dc435ba3dc4343de62aac1f01986c5b37cdac318`) — **Pending Bitcoin confirmation — submitted 2026-12-24 05:18 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `converse_no_pumping_dynamic_catalysis_v4.pdf.ots` certifies `converse_no_pumping_dynamic_catalysis_v4.pdf` (SHA-256 `7f53103d3d319d13070fd12c02f394dc18dfd188d489fade9df51959ffc7e758`) — **Pending Bitcoin confirmation — submitted 2026-12-24 05:18 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25451936
- **GitHub:** https://github.com/david44hello/paper_converse-no-pumping-dynamic-catalysis/tree/v4
- **Wayback Machine** (`https://zenodo.org/records/25451936`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_converse-no-pumping-dynamic-catalysis/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_converse-no-pumping-dynamic-catalysis`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_converse-no-pumping-dynamic-catalysis (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `converse_no_pumping_dynamic_catalysis_v4.pdf` and `converse_no_pumping_dynamic_catalysis_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
