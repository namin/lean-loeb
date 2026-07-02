# Tutorial: reading the obstruction

lean-keep's tutorial builds an instance; this one reads a proof. The whole
artifact is one file (`Loeb.lean`, eight theorems) whose proofs are one to
four lines each — all the work is in knowing what the symbols mean and
where each hypothesis bites. Every snippet below is quoted from compiled
code (this artifact's or Foundation's), with variable binders lightly
elided for readability; nothing is paraphrased.

## 1. The cast, in five definitions

All from Foundation (`FirstOrder/Incompleteness/ProvabilityAbstraction/Basic.lean`
unless noted). `T ⊢ σ` is provability of the sentence `σ` from theory `T`;
`🡒` is *internal* implication (a connective inside a sentence), as opposed
to the meta-level `→`. Keep that distinction in view — the entire subject
lives in the gap between them.

**A provability predicate** is a formula with one free variable, plus the
derivability condition D1 ("actual proofs are internally visible"):

```lean
structure Provability [L.ReferenceableBy L₀] (T₀ : Theory L₀) (T : Theory L) where
  prov : Semisentence L₀ 1
  /-- Derivability condition `D1` -/
  bew_def {σ : Sentence L} : T ⊢ σ → T₀ ⊢ prov/[⌜σ⌝]
```

`𝔅 σ` abbreviates `prov` applied to the Gödel number `⌜σ⌝` — the sentence
"σ is provable." Note the two theories: the *base* `T₀` reasons about
provability in the *object* `T`. Everywhere below `T₀ ⪯ T` (T extends T₀),
so what T₀ proves, T proves.

**D2 and D3** are the other Hilbert–Bernays–Löb conditions — internal
modus ponens, and internal visibility of internal provability:

```lean
class HBL2 (𝔅 : Provability T₀ T) where
  D2 {σ τ : Sentence L} : T₀ ⊢ 𝔅 (σ 🡒 τ) 🡒 𝔅 σ 🡒 𝔅 τ
class HBL3 where
  D3 {σ : Sentence L} : T₀ ⊢ 𝔅 σ 🡒 𝔅 (𝔅 σ)
```

**Diagonalization** supplies fixed points — for any formula θ, a sentence
provably equivalent to θ-of-its-own-Gödel-number:

```lean
class Diagonalization [L.ReferenceableBy L] (T : Theory L) where
  fixedpoint : Semisentence L 1 → Sentence L
  diag (θ) : T ⊢ fixedpoint θ 🡘 θ/[⌜fixedpoint θ⌝]
```

**Löb's theorem** is then Foundation's, not ours. Its proof diagonalizes
the *Kreisel sentence* `𝐊σ := fixedpoint "if I am provable, then σ"` and
runs it through D1–D3:

```lean
theorem löb_theorem (H : T ⊢ 𝔅 σ 🡒 σ) : T ⊢ σ
```

Read it as a trap: the only way to prove the internal reflection
`𝔅 σ 🡒 σ` is to have proved `σ` outright.

## 2. The asymmetry (LOEB.md §1), both halves as theorems

The free half. For a sentence you have *already proved*, the reflection
instance is trivial — `σ` implies anything-implies-`σ`. The `omit` is the
content: no derivability condition, no diagonalization, no Löb machinery:

```lean
omit [Diagonalization T₀] [T₀ ⪯ T] [𝔅.HBL] in
theorem instance_trust_free {σ : Sentence L} (h : T ⊢ σ) :
    T ⊢ 𝔅 σ 🡒 σ := by cl_prover [h]
```

The fatal half. Demand the same *for every sentence at once* — "my checker
can be trusted in the abstract" — and consistency is gone:

```lean
theorem selftrust_collapse
    (trust : ∀ σ : Sentence L, T ⊢ 𝔅 σ 🡒 σ) :
    Inconsistent T :=
  inconsistent_iff_provable_bot.mpr (löb_theorem (trust ⊥))
```

Walk the one-liner: `trust ⊥ : T ⊢ 𝔅 ⊥ 🡒 ⊥` — but `𝔅 ⊥ 🡒 ⊥` is just
`∼𝔅 ⊥`, the consistency sentence. Löb's trap springs: `T ⊢ ⊥`. So the
schema-vs-instance line is exactly Gödel II, and the collapse needs only
the single instance `σ := ⊥`. That is why the file's header calls the
whole development "Gödel II in tiling clothes" — the point is *locating*
the systems boundary on a classical theorem, not proving a new one.

Between the two halves sits a third position worth knowing: Foundation's
`Kreisel` class, `KR : T ⊢ 𝔅 σ → T ⊢ σ`, is the reflection *rule* —
meta-level, one sentence at a time — and it is *satisfied* by the standard
predicate of any Σ₁-sound theory. Rule: fine. Internalized schema: fatal.
That is LOEB.md's mediation-vs-delegation, already visible inside the
framework.

## 3. The tiling step

Now the successor. `A¹` reasons in `T` and builds `A⁰`; all it knows is
the design fact "`A⁰` acts only on proofs its checker accepts." To
conclude the successor's actions are safe, it needs, internally: whatever
the successor's checker proves is true (`trust`), and — since the
successor is supposed to be no weaker — whatever I prove, it proves
(`mono`):

```lean
theorem checker_swap_collapse (C : Sentence L → Sentence L)
    (mono : ∀ σ : Sentence L, T ⊢ 𝔅 σ 🡒 C σ)
    (trust : ∀ σ : Sentence L, T ⊢ C σ 🡒 σ) :
    Inconsistent T :=
  selftrust_collapse fun σ => C!_trans (mono σ) (trust σ)
```

Two things to read off the statement, not the proof:

- **`C` is an arbitrary function** `Sentence L → Sentence L`. Not a
  `Provability`, no derivability conditions, no theory `U` behind it —
  the successor *need not exist*. Compose the two beliefs and they are
  self-trust; the obstruction is entirely a fact about the predecessor's
  belief state.
- Both hypotheses are *internal* (`T ⊢ … 🡒 …`). The meta-level analogues
  are harmless — that is §2's asymmetry again.

The contrapositives are where the content faces forward, since consistent
systems are the ones we care about:

```lean
theorem trust_forces_descent [Consistent T] (C : Sentence L → Sentence L)
    (trust : ∀ σ : Sentence L, T ⊢ C σ 🡒 σ) :
    ∃ σ : Sentence L, T ⊬ 𝔅 σ 🡒 C σ
```

A consistent system that schema-trusts a successor *must* have a sentence
whose provability it cannot believe carries over: proof strength descends
with every delegation. This is the tiling paper's "telomere" as a theorem.
(`consistent_unreflective` is the same move applied to `selftrust_collapse`:
every consistent system fails a concrete reflection instance.) The proofs
extract a witness from a negated universal — that `Classical.byContradiction`
is the reason `Classical.choice` appears in the axiom audit.

## 4. Dropping to real arithmetic

Everything in §2–§3 is conditional on an interface. The `_arith` layer
discharges the interface with a real object: for any theory `T` with
`[T.Δ₁] [𝗜𝚺₁ ⪯ T]`, Foundation's `T.standardProvability` has `prov :=
T.provable` — the arithmetized Σ₁ provability formula built from actual
Gödel numbering of actual sequent proofs — and D1–D3 are *theorems* of its
bootstrapping development, not assumptions:

```lean
theorem checker_swap_collapse_arith [U.Δ₁]
    (mono : ∀ σ : ArithmeticSentence,
      T ⊢ T.provabilityPred σ 🡒 U.provabilityPred σ)
    (trust : ∀ σ : ArithmeticSentence,
      T ⊢ U.provabilityPred σ 🡒 σ) :
    Inconsistent T
```

Reading the hypotheses: `[T.Δ₁]` — the axiom set is Δ₁-definable, i.e.
the theory is recursively axiomatized (a checker you could implement);
`[𝗜𝚺₁ ⪯ T]` — strong enough to talk about its own proofs. These are the
standard preconditions of incompleteness, stated as typeclasses.

Why no concrete `T`? Naming PA or IΣ₁ itself requires their Δ₁-instances,
which in Foundation as pinned are *declared axioms* in its `Examples.lean`.
This artifact does not import that file, and `Audit.lean` pins every
theorem at exactly `[propext, Classical.choice, Quot.sound]` — so if those
axioms (or a `sorry`, or a `native_decide`) ever entered the dependency
cone, the build would fail.

## 5. Checking it yourself

```
lake update          # fetch pinned deps (Foundation has no tags; pinned by commit)
lake exe cache get   # Mathlib olean cache
lake build           # Foundation cone (~30 min first time), then Loeb + Audit
```

`Audit.lean` is `#guard_msgs in #print axioms` per theorem: the expected
footprint is part of the source, and a mismatch is a build error. To see
it work, add `sorry` to any proof in `Loeb.lean` and rebuild — the audit
fails before you ever read the theorem.

## 6. Where lean-keep fits — and why there is no import

The two artifacts are the two rows of `lean-keep/LOEB.md`'s closing table:

- `Keep.tower_safe`: swap *gates* forever, safety derived — because a gate
  certificate is a statement about a `Bool`-valued filter, proved in the
  ambient logic. No provability predicate occurs; Löb has nothing to grab.
- `LoebObstacle.checker_swap_collapse`: swap the *checker* under
  internalized trust — the certificate is now about provability itself,
  and Löb ends it.

There is deliberately no Lean-level connection: no theorem imports both,
because the bridge claim — "the gate tower's certificates contain no `□`"
— is an observation about lean-keep's formalization, not a provable
statement of either system. The pairing is an argument, made of two
theorems and one paragraph of prose.

## Exercises

1. *Sharpen the collapse.* `checker_swap_collapse` uses only `σ := ⊥`.
   State and prove the pointwise version (hypotheses `mono ⊥` and
   `trust ⊥` only). Then say in one sentence what `trust ⊥` and `mono ⊥`
   assert about consistency — you should find yourself re-deriving the
   usual proof of Gödel II.
2. *The conditions are load-bearing.* Foundation's `Rosser` class refines
   a provability predicate so that `T ⊢ 𝔅.con` becomes *provable*
   (`kreisel_remark`) — a theory can prove "consistency" for its Rosser
   predicate without collapsing. Which HBL condition fails for Rosser
   provability, and where exactly does the proof of `löb_theorem` use it?
3. *Derive `mono` from real inclusion.* For `T ⊆ U` (both Δ₁), prove
   `𝗜𝚺₁ ⊢ T.provabilityPred σ 🡒 U.provabilityPred σ` via Foundation's
   `provable_of_models` + `Derivable.of_ss` idiom, turning
   `checker_swap_collapse_arith`'s `mono` hypothesis into a theorem about
   actual theory extension. (A real project, not an afternoon: the subset
   condition must be moved inside the model.)
4. *Internalize the collapse.* `formalized_löb_theorem` is the T₀-internal
   Löb: `T₀ ⊢ 𝔅 (𝔅 σ 🡒 σ) 🡒 𝔅 σ`. State the internal version of
   `selftrust_collapse` — "internally, self-trust implies internal
   inconsistency" — and prove it in the same style. Which of D1–D3 do you
   touch that the external version never needed?
