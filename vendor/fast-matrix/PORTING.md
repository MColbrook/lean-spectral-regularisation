# Compatibility with Lean 4.35.0

The local port uses explicit `module` headers, public imports and exposed public sections. Where the upstream proof depends on private declarations from imports, the port uses `import all` and Lean's `backward.privateInPublic` compatibility option. The module headers carry modification notices.

Two proofs required local changes. The nonnegative product inequality in `ProductBounds` uses mathlib's `Finset.prod_le_prod₀`. The proof of `child_map_inj` explicitly closes both generated `hn1` side goals. These changes preserve the mathematical statements.

The local files are identified by their SHA-256 digests. The upstream references distinguish the original construction, the extension to all fields and the fixed-point theorem. [Source map](pin.json) · [Upstream proofs and licences](UPSTREAM.md)
