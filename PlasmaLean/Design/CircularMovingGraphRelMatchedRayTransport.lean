/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayCut

/-! # Uniform transport of a localized force to the common ball -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank

open PhaseData Dilute.FirstFlux Forms CoilControl CoilControl.SmoothBoundary CurvedFace Mollifier Mollifier.Residual

variable {O K W U V : Set Space} {b : Surface O} {r M : ℝ}
  {f : Space → Space} {ψ φ χ : Space → ℝ}


theorem layer_integral (b : Surface O) (m : 0 < M) :
    ∃ ε N : ℝ, 0 < ε ∧ 0 < N ∧ ∀ r ∈ Ioc (0:ℝ) ε, ∀ f : Space → Space,
      Estimates b r M f → ∀ K, tsupport f ⊆ K → (∫ x in K, ‖f x‖) ≤ N*r := by
  obtain ⟨ε,B,h,u,l⟩ := Inward.volume_bound b
  refine ⟨ε,B*(M*(M+1)),h,by positivity,?_⟩
  intro r hr f e K s
  have eq (A : Set Space) (t : tsupport f ⊆ A) :
      (∫ x in A, ‖f x‖) = ∫ x, ‖f x‖ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport f from fun a => hx (t a))]
  rw [eq K s,← eq _ (Inward.supported e)]
  have c := closed_layer b r
  have bound : (∫ x in cthickening r (frontier O), ‖f x‖) ≤
      ∫ _ in cthickening r (frontier O), M*(M+1) :=
    setIntegral_mono_on (load e).integrable.norm.integrableOn
      (integrableOn_const c.measure_lt_top.ne) c.measurableSet (fun x _ => e.uniform hr.1 m x)
  rw [setIntegral_const,smul_eq_mul] at bound
  rw [mul_right_comm]
  exact bound.trans (mul_le_mul_of_nonneg_right (l r hr) (by positivity))

/-- Uniformity on compact subsets lets us use a single cutoff for all
thicknesses at each induction step. -/
def LocalTransfer (b : Surface O) (W : Set Space) (φ : Space → ℝ) (V : Set Space) : Prop :=
  ∀ K, IsCompact K → K ⊆ V → ∀ M : ℝ, 0 < M →
    ∃ ε B : ℝ, 0 < ε ∧ 0 ≤ B ∧ ∀ r ∈ Ioc (0:ℝ) ε, ∀ f : Space → Space,
      Estimates b r M f → tsupport f ⊆ K →
        Relative W (fraction r O) r B (fun y => f y - deposit φ f y)

theorem Collar.local_transfer (g : Collar b W U) (a : Anchor φ) (u : tsupport φ ⊆ U)
    {x : Space} (hx : x ∈ frontier O) :
    ∃ V : Set Space, IsOpen V ∧ x ∈ V ∧ LocalTransfer b W φ V := by
  obtain ⟨V,ψ,o,j,d,s,t,l⟩ := g.localize x hx
  refine ⟨V,o,j,?_⟩
  intro K c v M m
  obtain ⟨δ,n,q⟩ := g.full
  obtain ⟨η,A,i,p,y⟩ := l M m
  obtain ⟨ε,N,k,h,e⟩ := layer_integral b m
  obtain ⟨C,w⟩ := kernel_bound d c
  obtain ⟨B,bn,z⟩ := transfer g.op g.connected g.inside d a s u c h.le
  refine ⟨min (min 1 δ) (min η ε),cost ψ C A N+B,by positivity,
    add_nonneg (cost_nonneg _ w.nonneg p.le h.le) bn,?_⟩
  intro r hr f hf fs
  obtain ⟨hd,he⟩ := le_min_iff.mp hr.2
  obtain ⟨r₁,rδ⟩ := le_min_iff.mp hd
  obtain ⟨rη,rε⟩ := le_min_iff.mp he
  have m₁ := e r ⟨hr.1,rε⟩ f hf K fs
  have i₁ := move_relative d (load hf) c fs w (y r ⟨hr.1,rη⟩ f hf (fs.trans v))
    p.le h.le (Mollifier.range hr.1 O) ⟨hr.1.le,r₁⟩ m₁
    ((region_mono _ (fs.trans v)).trans t)
  have i₂ := z (fraction r O) (fun x => (Mollifier.range hr.1 O x).1)
    (q r ⟨hr.1,rδ⟩) r ⟨hr.1.le,r₁⟩ f (load hf) fs m₁
  simpa only [sub_add_sub_cancel] using i₁.add i₂

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
