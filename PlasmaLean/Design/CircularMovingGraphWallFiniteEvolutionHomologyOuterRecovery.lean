/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterTransfer

/-! # Recovering the trajectory from surface labels and stopping at a prescribed displacement -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace Affine

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


/-- These are the only extra motion data for the pressure-work test.
The center can move freely. Neither a global law nor a boundary jet is assumed. -/
def Labels (v : TraceVacuum l j A M G F) (m : Paths) (t : ℝ) (d : ℝ × Space) :=
  EqOn (m.shell t) (move d) (range (Forms.torusMap v.S v.w))

theorem recover (w : Solution v H W μ p q ρ σ γ m I) :
    ∃ f : ℝ → ℝ × Space, ContDiff ℝ 2 f ∧ f 0 = 0 ∧
      ∀ t d, Labels v m t d → f t = d := by
  obtain ⟨x,hx,y,hy,n⟩ := torus_nontrivial v.dom.outer
  have p := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr n))
  let r := fun t => ⟪x-y,m.shell t x-m.shell t y⟫ / ‖x-y‖^2
  let f := fun t => (r t - 1,m.shell t x - r t • x)
  have g (x : Space) : ContDiff ℝ 2 (fun t => m.shell t x) :=
    w.motion.shell.comp (contDiff_id.prodMk contDiff_const)
  have b : ContDiff ℝ 2 r :=
    (contDiff_const.inner ℝ ((g x).sub (g y))).div_const _
  have k (t d) (h : Labels v m t d) : f t = d := by
    have l : m.shell t x - m.shell t y = (1+d.1) • (x-y) := by
      rw [h hx,h hy,move,move,smul_sub]
      abel
    have j : r t = 1+d.1 := by
      unfold r
      rw [l,real_inner_smul_right,real_inner_self_eq_norm_sq,
        mul_div_cancel_right₀ _ p]
    unfold f
    rw [j,h hx,move,add_sub_cancel_left,add_sub_cancel_left,Prod.mk.eta]
  refine ⟨f,(b.sub contDiff_const).prodMk ((g x).sub (b.smul contDiff_const)),k 0 0 ?_,k⟩
  intro z _
  simp [w.launch.2.1,move]

theorem first_reach {g : ℝ → ℝ} (h : Continuous g) (a : g 0 = 0)
    (p : 0 < s) (b : s ≤ g 1) :
    ∃ r ∈ Ioc (0:ℝ) 1, g r = s ∧ ∀ t ∈ Icc 0 r, g t ≤ s := by
  obtain ⟨t,k,e⟩ := intermediate_value_Icc zero_le_one h.continuousOn
    (show s ∈ Icc (g 0) (g 1) from ⟨a.le.trans p.le,b⟩)
  let K := Icc (0:ℝ) 1 ∩ {x | g x = s}
  have c : IsCompact K := isCompact_Icc.inter_right (isClosed_eq h continuous_const)
  obtain ⟨r,d,m⟩ := c.exists_isMinOn (show K.Nonempty from ⟨t,k,e⟩) continuousOn_id
  have i : g r = s := d.2
  have j : r ≠ 0 := fun q => p.ne (a.symm.trans (q ▸ i))
  refine ⟨r,⟨lt_of_le_of_ne d.1.1 j.symm,d.1.2⟩,i,?_⟩
  intro t ht
  by_contra! l
  obtain ⟨x,hx,y⟩ := intermediate_value_Icc ht.1 h.continuousOn
    (show s ∈ Icc (g 0) (g t) from ⟨a.le.trans p.le,l.le⟩)
  have v : r ≤ x := m (show x ∈ K from ⟨⟨hx.1,hx.2.trans (ht.2.trans d.1.2)⟩,y⟩)
  exact l.ne ((congrArg g (le_antisymm ht.2 (v.trans hx.2))).trans i).symm

end Affine

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
