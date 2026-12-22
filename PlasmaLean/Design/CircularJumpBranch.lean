/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBadStacks

/-! # Exact equilibria on a family of shells with a fixed intermediate field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open Stress PhaseData
variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space} (d : SectionWitness F R z ι)

def DropFamily (V : Set Space) (B : Space → Space) (L μ P Q Ω β : ℝ) :=
  ∃ γ : ℝ, 0 < γ ∧ ∃ᶠ ω in 𝓝 Ω, ω ≠ Ω ∧
    let x := (d.k:ℝ)-ω/(2*π)
    x ∈ CoilControl.retained γ 3 ∧ Irrational x ∧
    ∃ Z : ℝ → Plane, ShellControl d V B Z ω ∧ SweptTorus V B Z ω d.k ∧
      Disjoint (sweepRange B Z ω d.k) (closure (core R z)) ∧
      let K := sweptMap B Z ω d.k
      (∀ φ, meridional K (L • B) φ = L*(2*π*β)) ∧
      Nonempty (MarkedSeed K (B ∘ K) x β) ∧
      JumpWindow K (B ∘ K) x β γ ∧
      (β = 0 → ZeroStacks R z (sweepR B Z ω d.k) (sweepZ B Z ω d.k)
        V (L • target p) B L μ P Q x) ∧
      ∀ ξ : ℝ, 0 < ξ → ∃ Δ : ℝ, 0 < Δ ∧ ∀ H : ℝ, H < Q → Q-H < Δ →
        ∃ b : ℝ, |b-β| < ξ ∧ ExactStack R z (sweepR B Z ω d.k) (sweepZ B Z ω d.k)
          V (L • target p) B L μ P Q H x b

theorem drop_family {L μ P Q Ω β : ℝ}
    (o : IrrationalTorus p R z ι) (vf : VacuumField domain (L • target p))
    (vg : VacuumField V (L • B)) (pm : 0 < μ) (pl : 0 < L)
    (tgi : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = (L • B) (torusMap R z y))
    (ji : ∀ y, ‖(L • B) (torusMap R z y)‖^2 = ‖(L • target p) (torusMap R z y)‖^2 + 2*μ*(P-Q))
    (fam : JumpFamily d V B L Ω β) : DropFamily d V B L μ P Q Ω β := by
  obtain ⟨_,_,_,get⟩ := fam
  obtain ⟨γ,pg,lg,fr⟩ := get 1 one_pos
  refine ⟨γ,pg,fr.mono ?_⟩
  rintro ω ⟨ne,freq,Z,sh,tor,out,_,mer,⟨seed⟩⟩
  have fx := retained_offset d freq.1
  rw [offset,mul_div_cancel_left₀ _ two_pi_pos.ne'] at fx
  have win := jump_window tor.2.2.2.2.1 seed pg lg
  have tangent (q) : ∃ v, fderiv ℝ (sweptMap B Z ω d.k) q v = (L • B) (sweptMap B Z ω d.k q) := by
    obtain ⟨l,pl,el⟩ := seed.vel q
    refine ⟨(L/l) • ((d.k:ℝ)-ω/(2*π),1),?_⟩
    rw [map_smul,el,smul_smul,div_mul_cancel₀ _ pl.ne']
    rfl
  refine ⟨ne,fx,CoilControl.retained_irrational pg fx,Z,sh,tor,out,mer,⟨seed⟩,win,?_,
    fixed_drop sh.2 vf vg (field_tangent o L) tgi tangent pm pl ji fx win⟩
  intro e
  subst β
  obtain ⟨c,pc,lc,hc⟩ := freq.2
  have marked := retained_offset d hc
  rw [offset,mul_div_cancel_left₀ _ two_pi_pos.ne'] at marked
  exact zero_stacks sh.2 vf vg (field_tangent o L) tgi tangent pm ji
    (zero_window tor.2.2.2.2.1 seed pc lc marked)

end Persist

end PlasmaLean.Circular.Construction.Flow
