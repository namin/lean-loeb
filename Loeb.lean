/-
  lean-loeb — the Löbian boundary of gated self-modification, machine-checked.

  lean-keep proves the permitted side: a tower that swaps *gates* — policies
  checked at admission time by one fixed kernel — is safe along every
  reachable trace, each installed gate's soundness derived rather than
  assumed (`Keep.tower_safe`). Its companion note `lean-keep/LOEB.md` argues
  in prose where that stops: the same move for the *checker* is blocked by
  Löb's theorem. This artifact mechanizes the blocked side, so both rows of
  LOEB.md's closing table are theorems.

  The setting is the Foundation library's incompleteness development
  (FormalizedFormalLogic/Foundation): an abstract provability predicate
  `Provability T₀ T` under the Hilbert–Bernays–Löb derivability conditions
  and diagonalization, whose Löb theorem (`ProvabilityAbstraction.löb_theorem`)
  is instantiated — with D1–D3 genuinely proved from arithmetized proof
  theory, not assumed — by `Theory.standardProvability` for any
  Δ₁-axiomatized arithmetic theory extending IΣ₁.

  The statements mechanize the asymmetry of LOEB.md §1, both halves:

  * `instance_trust_free` — trust in a *particular* proved sentence is
    trivially available. (One-at-a-time trust: free.)
  * `selftrust_collapse` — trust in one's own proofs *in the abstract* —
    the internalized soundness schema `□σ → σ` — is inconsistency.
    (Schema-trust: fatal, not merely unprovable.)
  * `checker_swap_collapse` — the tiling step. A system that internally
    trusts a successor checker it believes at-least-as-strong is already
    inconsistent. The successor carries *no assumptions whatsoever* — `C`
    is any formula family; the obstruction lives entirely in the
    predecessor's beliefs about it.
  * `trust_forces_descent` — the telomere, as a theorem: a *consistent*
    system that schema-trusts a successor must fail to believe some part
    of its own strength survives into it. Proof strength provably descends
    with delegation.

  Each has an `_arith` instance where `□` is the standard (arithmetized)
  provability predicate of a real theory.

  Scope, honestly: the collapse factors through the single sentence ⊥ —
  it is Gödel II wearing tiling clothes, which is the point: the "trust
  decision over an open-ended future" of LOEB.md §2 is already fatal at
  one sentence. The `_arith` statements are parametric over `[T.Δ₁]`
  `[𝗜𝚺₁ ⪯ T]`; naming a concrete such theory (PA, IΣ₁ itself) routes, in
  Foundation as pinned, through two declared-axiom Δ₁-definability
  instances in its `Examples.lean`, which this artifact does not import —
  the axiom audit stays clean of them.

  References: Yudkowsky–Herreshoff, *Tiling Agents for Self-Modifying AI,
  and the Löbian Obstacle* (2013); Löb 1955; lean-keep/LOEB.md for the
  systems reading.
-/
import Foundation.FirstOrder.Incompleteness.Löb

namespace LoebObstacle

open LO LO.Entailment LO.FirstOrder LO.FirstOrder.ProvabilityAbstraction

/-! ## 1. Abstract: any provability predicate satisfying HBL + diagonalization -/

section Abstract

variable {L : Language} [L.ReferenceableBy L] [L.DecidableEq]
  {T₀ T : Theory L} [Diagonalization T₀] [T₀ ⪯ T]
  {𝔅 : Provability T₀ T} [𝔅.HBL]

omit [Diagonalization T₀] [T₀ ⪯ T] [𝔅.HBL] in
/-- **One-at-a-time trust is free.** For any sentence the system has
    actually proved, the reflection instance `□σ → σ` is trivially
    provable (by weakening — note the `omit`: no derivability condition,
    no diagonalization, no Löb machinery is needed). This is the permitted
    half of the asymmetry: handed a particular derivation, the system may
    conclude its conclusion. -/
theorem instance_trust_free {σ : Sentence L} (h : T ⊢ σ) :
    T ⊢ 𝔅 σ 🡒 σ := by cl_prover [h]

/-- **Schema-trust is inconsistency.** If the system proves the
    internalized soundness schema — `□σ → σ` for *every* σ, "my checker
    can be trusted in the abstract" — then it is inconsistent. Direct from
    Löb's theorem at the single instance σ := ⊥ (Gödel II is exactly that
    instance). -/
theorem selftrust_collapse
    (trust : ∀ σ : Sentence L, T ⊢ 𝔅 σ 🡒 σ) :
    Inconsistent T :=
  inconsistent_iff_provable_bot.mpr (löb_theorem (trust ⊥))

/-- **The checker-swap collapse (the tiling step).** Suppose the system
    delegates to a successor checker: internally, it believes the successor
    proves at least what it proves (`mono`), and it trusts the successor's
    proofs in the abstract (`trust`). Then it is inconsistent.

    `C` is an arbitrary formula family — the successor need not satisfy
    any derivability condition, need not be a provability predicate, need
    not exist. The obstruction is entirely a fact about the predecessor's
    beliefs: composed, they are self-trust, and Löb applies. -/
theorem checker_swap_collapse (C : Sentence L → Sentence L)
    (mono : ∀ σ : Sentence L, T ⊢ 𝔅 σ 🡒 C σ)
    (trust : ∀ σ : Sentence L, T ⊢ C σ 🡒 σ) :
    Inconsistent T :=
  selftrust_collapse fun σ => C!_trans (mono σ) (trust σ)

/-- **Trust forces descent (the telomere).** A *consistent* system that
    schema-trusts a successor checker must fail to believe its own
    strength is preserved: there is a sentence for which it cannot prove
    "if I prove it, the successor proves it." Delegation is paid for in
    proof strength, provably. -/
theorem trust_forces_descent [Consistent T] (C : Sentence L → Sentence L)
    (trust : ∀ σ : Sentence L, T ⊢ C σ 🡒 σ) :
    ∃ σ : Sentence L, T ⊬ 𝔅 σ 🡒 C σ := by
  by_contra hC
  have mono : ∀ σ : Sentence L, T ⊢ 𝔅 σ 🡒 C σ :=
    fun σ => Classical.byContradiction fun h => hC ⟨σ, h⟩
  exact not_consistent_iff_inconsistent.mpr
    (checker_swap_collapse C mono trust) inferInstance

/-- The contrapositive of `selftrust_collapse` in witness form — the
    classical fact that local reflection is not fully provable: every
    consistent system has a sentence for which it cannot prove even the
    single reflection instance `□σ → σ`. Schema-trust does not fail
    somewhere exotic; it fails on a concrete sentence. -/
theorem consistent_unreflective [Consistent T] :
    ∃ σ : Sentence L, T ⊬ 𝔅 σ 🡒 σ := by
  by_contra hC
  have trust : ∀ σ : Sentence L, T ⊢ 𝔅 σ 🡒 σ :=
    fun σ => Classical.byContradiction fun h => hC ⟨σ, h⟩
  exact not_consistent_iff_inconsistent.mpr
    (selftrust_collapse trust) inferInstance

end Abstract

/-! ## 2. Arithmetic: the standard provability predicate of a real theory

`□` below is not an abstract interface: `Theory.provabilityPred` is the
arithmetized Σ₁ provability formula, and its derivability conditions are
theorems of Foundation's bootstrapping development. Hypotheses `[T.Δ₁]`
`[𝗜𝚺₁ ⪯ T]`: any Δ₁-axiomatized extension of IΣ₁. -/

section Arithmetic

open LO.FirstOrder.Arithmetic

variable {T U : ArithmeticTheory} [T.Δ₁] [𝗜𝚺₁ ⪯ T]

/-- `selftrust_collapse` for the standard provability predicate. -/
theorem selftrust_collapse_arith
    (trust : ∀ σ : ArithmeticSentence, T ⊢ T.provabilityPred σ 🡒 σ) :
    Inconsistent T :=
  selftrust_collapse (𝔅 := T.standardProvability) trust

/-- `checker_swap_collapse` where both predecessor and successor carry
    real (arithmetized) provability predicates. -/
theorem checker_swap_collapse_arith [U.Δ₁]
    (mono : ∀ σ : ArithmeticSentence,
      T ⊢ T.provabilityPred σ 🡒 U.provabilityPred σ)
    (trust : ∀ σ : ArithmeticSentence,
      T ⊢ U.provabilityPred σ 🡒 σ) :
    Inconsistent T :=
  checker_swap_collapse (𝔅 := T.standardProvability)
    (fun σ => U.provabilityPred σ) mono trust

/-- `trust_forces_descent` for standard provability predicates. -/
theorem trust_forces_descent_arith [U.Δ₁] [Consistent T]
    (trust : ∀ σ : ArithmeticSentence,
      T ⊢ U.provabilityPred σ 🡒 σ) :
    ∃ σ : ArithmeticSentence,
      T ⊬ T.provabilityPred σ 🡒 U.provabilityPred σ :=
  trust_forces_descent (𝔅 := T.standardProvability)
    (fun σ => U.provabilityPred σ) trust

end Arithmetic

end LoebObstacle
