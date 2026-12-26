/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCoilVacuum
public import PlasmaLean.Design.CircularMovingSideBalance

/-! # From magnetic traces to equilibrium throughout the complement of the coils -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields MeasureTheory Vacuum Axis Fields.QSRank
open CoilControl SmoothBoundary PhaseData Forms Stress
open scoped Classical
open scoped RealInnerProductSpace



variable {K : Set Space} {n : ℕ}

/-- Tangency and vacuum data on the moved domains, before imposing the two
pressure conditions. Only the value of the incident jet on the outer face is used. -/
structure TraceVacuum (l : ℝ) (j : Jet K n) (a b d e : AnglePoint → Space) where
  R : ℝ → ℝ → ℝ
  z : ℝ → ℝ → ℝ
  S : ℝ → ℝ → ℝ
  w : ℝ → ℝ → ℝ
  U : Set Space
  V : Set Space
  F : Space → Space
  G : Space → Space
  correction : HarmonicSide (core S w)ᶜ
  finite : MemLp correction.Y 2 (volume.restrict (core S w)ᶜ)
  dom : StackDomains R z S w U V K
  nested : closure (core R z) ⊆ core S w
  inside : closure (core S w) ⊆ interior K
  coreVac : SideVacuum U (core R z) F
  shellVac : SideVacuum V (core S w \ closure (core R z)) G
  trace₁ : ∀ q, F (torusMap R z q) = l • a q
  trace₂ : ∀ q, G (torusMap R z q) = l • b q
  trace₃ : ∀ q, G (torusMap S w q) = l • d q
  trace₄ : ∀ q, jetValue j ⟨torusMap S w q,(dom.outside (mem_range_self q)).2⟩ +
    correction.Y (torusMap S w q) = l • e q
  tangent₁ : ∀ q, ∃ v, fderiv ℝ (torusMap R z) q v = l • a q
  tangent₂ : ∀ q, ∃ v, fderiv ℝ (torusMap R z) q v = l • b q
  tangent₃ : ∀ q, ∃ v, fderiv ℝ (torusMap S w) q v = l • d q
  tangent₄ : ∀ q, ∃ v, fderiv ℝ (torusMap S w) q v = l • e q

namespace TraceVacuum
variable {l : ℝ} {j : Jet K n} {a b d e : AnglePoint → Space}
    (t : TraceVacuum l j a b d e)

def pressure (p q : ℝ) : Space → ℝ :=
  (core t.R t.z).piecewise (fun _ => p) ((core t.S t.w).piecewise (fun _ => q) (fun _ => 0))

def field (H : Space → Space) : Space → Space :=
  (core t.R t.z).piecewise t.F ((core t.S t.w).piecewise t.G (H + t.correction.Y))

private theorem recover_jump {x y : Space} {μ p q : ℝ} (pl : 0 < l)
    (h : ‖y‖^2 - ‖x‖^2 = 2*(μ*(p-q)/l^2)) :
    ‖l • y‖^2 = ‖l • x‖^2 + 2*μ*(p-q) := by
  rw [norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,sq_abs]
  field_simp at h
  linarith

theorem balance {C : Set Space} {H : Space → Space}
    (vac : VacuumField Cᶜ H) (sub : K ⊆ Cᶜ) (ej : j = jet K n H)
    {μ p q : ℝ} (pm : 0 < μ) (pl : 0 < l)
    (fi : ∀ r, ‖b r‖^2 - ‖a r‖^2 = 2*(μ*(p-q)/l^2))
    (fo : ∀ r, ‖e r‖^2 - ‖d r‖^2 = 2*(μ*(q-0)/l^2)) :
    Equilibrium Cᶜ μ (t.pressure p q) (t.field H) := by
  have dom : StackDomains t.R t.z t.S t.w t.U t.V Cᶜ :=
    { t.dom with outside := fun _ h => ⟨(t.dom.outside h).1,sub (t.dom.outside h).2⟩ }
  let E := Cᶜ \ closure (core t.S t.w)
  have op : IsOpen E := vac.isOpen.sdiff isClosed_closure
  have ve := (vac.mono op sdiff_subset).add
    (t.correction.vacuum op (fun _ hx h => hx.2 (subset_closure h)))
  have side : SideVacuum Cᶜ E (H + t.correction.Y) :=
    ⟨vac.isOpen,(vac.contDiffOn.of_le (by norm_num)).add t.correction.cy.contDiffOn,
      ve.div_eq_zero,ve.curl_eq_zero⟩
  have ext (r) : (H + t.correction.Y) (torusMap t.S t.w r) = l • e r := by
    have h := t.trace₄ r
    have ev (x : ↥K) : jetValue j x = H x := by rw [ej,jetValue_vacuum vac sub]
    rw [ev] at h
    exact h
  have inc : core t.S t.w ⊆ Cᶜ := subset_closure.trans (t.inside.trans (interior_subset.trans sub))
  have eq := stack_balance_side dom t.coreVac t.shellVac side
    (fun r => by rw [t.trace₁]; exact t.tangent₁ r)
    (fun r => by rw [t.trace₂]; exact t.tangent₂ r)
    (fun r => by rw [t.trace₃]; exact t.tangent₃ r)
    (fun r => by rw [ext]; exact t.tangent₄ r) pm
    (p := p) (q := q) (r := 0)
    (fun r => by rw [t.trace₁,t.trace₂]; exact recover_jump pl (fi r))
    (fun r => by rw [t.trace₃,ext]; exact recover_jump pl (fo r))
  rw [union_eq_self_of_subset_left inc] at eq
  exact eq

end TraceVacuum
end PlasmaLean.Circular.Construction.Flow.Persist
