/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterRecover

/-! # Regularization of observed shape histories on compact time windows -/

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

namespace Slip

open Outer.Affine

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


theorem extend (k : IsCompact I)
    (h : ∀ t ∈ I, ContDiffAt ℝ 2 f t ∧ 0 < 1+(f t).1) :
    ∃ g : ℝ → ℝ × Space, ContDiff ℝ 2 g ∧
      (∀ t, 0 < 1+(g t).1) ∧ ∀ t ∈ I, g =ᶠ[𝓝 t] f := by
  let U := {t | ContDiffAt ℝ 2 f t ∧ 0 < 1+(f t).1}
  have o : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have d : ContDiffAt ℝ 2 f t := ht.1
    have c : ContinuousAt (fun t => 1+(f t).1) t :=
      continuousAt_const.add d.continuousAt.fst
    exact inter_mem (d.eventually (by norm_num)) (c.eventually (lt_mem_nhds ht.2))
  obtain ⟨δ,p,e⟩ := k.exists_cthickening_subset_open o (show I ⊆ U from fun _ hx => h _ hx)
  obtain ⟨χ,c,r,u,b⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2)
    isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' p (half_lt_self p) I)
  have j : tsupport χ ⊆ U := by
    unfold tsupport
    rw [u]
    exact (closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening).trans e
  refine ⟨χ • f,contDiff_iff_contDiffAt.mpr ?_,?_,?_⟩
  · intro t
    by_cases i : t ∈ tsupport χ
    · exact (show ContDiff ℝ 2 χ by simpa using c).contDiffAt.smul (j i).1
    apply (contDiffAt_const (c:=(0:ℝ × Space))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp i] with s hs
    rw [Pi.smul_apply',hs,Pi.zero_apply,zero_smul]
  · intro t
    change 0 < 1 + χ t * (f t).1
    obtain ⟨q,l⟩ := r (mem_range_self t)
    rcases q.eq_or_lt with a|a
    · simp [← a]
    have i := (j (subset_tsupport χ (show χ t ≠ 0 from a.ne'))).2
    nlinarith [mul_pos a i]
  intro t ht
  filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening (half_pos p) _ ht)]
    with s hs
  rw [Pi.smul_apply',(b _).mp (thickening_subset_cthickening _ _ hs),one_smul]

theorem solution_on {I' : Set ℝ} (w : Solution v H W μ p q ρ σ γ m I) (h : I' ⊆ I) :
    Solution v H W μ p q ρ σ γ m I' := by
  let a := w.motion
  exact ⟨⟨a.inner,a.shell,a.gap,fun _ j => a.corePos _ (h j),fun _ j => a.shellPos _ (h j),
    fun _ j => a.chart _ (h j),fun _ j => a.coreImage _ (h j),fun _ j => a.shellImage _ (h j)⟩,
    w.launch,w.innerMass,w.shellMass,w.adiabatic,fun _ j => w.equations _ (h j)⟩

def Observed (v : TraceVacuum l j A M G F) (m : Paths) (t : ℝ) (d : ℝ × Space) :=
  0 < 1+d.1 ∧ m.shell t '' range (Forms.torusMap v.S v.w) = move d '' range (Forms.torusMap v.S v.w)

include u

theorem observed (a : MotionOn v W m I) (ht : t ∈ I) :
    Observed v m t d ↔ 0 < 1+d.1 ∧ Shape v m t d := by
  obtain ⟨_,_,e⟩ := MotionOn.face_images u a ht
  rw [Observed,e,Shape,Faces.last u]

end Slip

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
