# local-constants-lean

Classical results from the literature that our papers need, formalized in Lean 4 + Mathlib, written
in Mathlib style and aimed at upstreaming to Mathlib. The finite part covers Gauss and Jacobi sums,
Stickelberger, Hasse–Davenport, Gross–Koblitz, Bernoulli nonvanishing and Fourier analysis on unit
groups. The local part covers local fields, Herbrand functions, the Weil group, Tate's local
constants of characters, conductors and induction. The repository also holds the "assumption
packages": structures that record published theorems resting on foundations Mathlib lacks.

## Status

Work in progress. The finite part and the local part used by the character forms (local fields, smooth characters, leading elements, Tate's constant, stationary phase, Deligne's twisting formula) are proved. The other local modules are placeholders.

## Layout

| Path | Contents |
|---|---|
| `LocalConstants/Finite/` | Results over finite fields and on `(ZMod D)ˣ` |
| `LocalConstants/Local/` | Results on local fields and their representations |
| `LocalConstants/Packages/` | Assumption packages, one file per family |
| `LocalConstants/Spec.lean` | Frozen audit file |
| `LocalConstants/Tests.lean` | Sanity tests |
| `docs/PaperCorrespondence.md` | Correspondence with the literature and the papers |
| `docs/Auditing.md` | What a build certifies, trusted base, reproducibility |

## Dependency chain

This is the first of four repositories, each depending only on those before it:

1. **local-constants-lean** (`LocalConstants`), this repository; depends on Mathlib
2. gauss-sum-converse-lean (`GaussSumConverse`)
3. weil-converse-lean (`WeilConverse`)
4. weil-converse-gl-lean (`WeilConverseGL`)

## Building

The project uses Lean `v4.37.1` (see `lean-toolchain`) and Mathlib `v4.37.1` (pinned in
`lake-manifest.json`).

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```

CI builds the project on every push and pull request.

## Conventions

- **Namespaces.** Every declaration lives under the root namespace `LocalConstants`, or under
  Mathlib's own namespaces where it extends a Mathlib notion, so that it can be upstreamed.
- **Style.** Mathlib naming, style and generality.
- **Assumption packages** are structures passed as arguments to the theorems that use them. They
  are never declared with `axiom`.
- **`Spec.lean`** is the frozen audit file: it restates the approved statements and guards the
  definitions and axioms they use. See [docs/Auditing.md](docs/Auditing.md).

## License

Released under the Apache 2.0 license; see [`LICENSE`](LICENSE).
