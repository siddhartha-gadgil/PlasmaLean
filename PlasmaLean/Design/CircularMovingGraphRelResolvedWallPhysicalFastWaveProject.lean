/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveFront

/-! # Smooth probes of both free field components -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open MaxwellGroup.Kirchhoff WaveZone Discrepancy.Exterior

variable {U V A B : MaxwellGroup.State} {D : Set Space} {f : Space → Space}

/-- Applying the generator to a supported smooth test does not enlarge
its support. This keeps the detector fixed in both parity channels. -/
theorem probe_graph (P : Space →L[ℝ] MaxwellGroup.Fiber)
    (m : ContDiff ℝ ∞ f) (k : HasCompactSupport f) (j : tsupport f ⊆ D) :
    ∃ A B : MaxwellGroup.State, Graph A B ∧ (∀ᵐ x, A x = P (f x)) ∧
      (∀ᵐ x, x ∉ D → A x = 0) ∧ (∀ᵐ x, x ∉ D → B x = 0) := by
  let g := P ∘ f
  have c : ContDiff ℝ 1 g := P.contDiff.comp (m.of_le (by simp))
  have a : HasCompactSupport g := k.comp_left (map_zero P)
  have s : tsupport g ⊆ D := by
    refine Subset.trans (closure_mono ?_) j
    intro z hz r
    exact hz (by simp [g,r])
  have v : MemLp g 2 volume := c.continuous.memLp_of_hasCompactSupport a
  have e := curl_reg c a
  have u : MemLp (curlFull g) 2 volume :=
    (((e 0).1.add (e 1).1).add (e 2).1).memLp_of_hasCompactSupport
      (((e 0).2.add (e 1).2).add (e 2).2)
  refine ⟨v.toLp _,u.toLp _,classical_graph c a v.coeFn_toLp u.coeFn_toLp,
    v.coeFn_toLp,?_,?_⟩
  · filter_upwards [v.coeFn_toLp] with z q n
    exact q.trans (image_eq_zero_of_notMem_tsupport (mt (@s z) n))
  filter_upwards [u.coeFn_toLp] with z q n
  have w : fderiv ℝ g z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun y => n (s (tsupport_fderiv_subset ℝ y)))
  have v0 (i : Fin 3) : MaxwellGroup.block (coord i) 0 = 0 := by
    ext a
    fin_cases a <;> simp [MaxwellGroup.block]
  exact q.trans (by simp [curlFull,curlPart,w,v0])

theorem probe_read (P : Space →L[ℝ] MaxwellGroup.Fiber)
    (R : MaxwellGroup.Fiber →L[ℝ] Space)
    (q : ∀ a x, (inner ℂ a (P x)).re = ⟪R a,x⟫)
    (h : ∀ᵐ x, A x = P (f x)) (l : inner ℂ U A = 0) :
    (∫ x, ⟪R (U x),f x⟫) = 0 := by
  have g : (∫ x, ⟪R (U x),f x⟫) = (inner ℂ U A).re := by
    rw [L2.inner_def,← Complex.reCLM_apply,← Complex.reCLM.integral_comp_comm
      (L2.integrable_inner _ _)]
    apply integral_congr_ae
    filter_upwards [h] with x i
    rw [i]
    exact (q _ _).symm
  rw [g,l,Complex.zero_re]

theorem probes (d : Loaded b W S w Λ)
    (a : Passed (fieldCurl (Traces.physical v w Λ)) D t) (p : 0 ≤ t)
    (c : ContDiff ℝ ∞ f) (k : HasCompactSupport f) (j : tsupport f ⊆ D) :
    (∫ z, ⟪readE (freeState d t z),f z⟫) = 0 ∧
      (∫ z, ⟪readB (freeState d t z),f z⟫) = 0 := by
  obtain ⟨V,h,r⟩ := launch_graph d
  have m := launch_parity d
  constructor
  · obtain ⟨A,B,y,g,n,_⟩ := probe_graph injection c k j
    have l : Kirchhoff.reverse A = A := by
      apply Lp.ext
      filter_upwards [g,reverse_ae A] with x i z
      rw [z,i]
      ext w
      fin_cases w <;> simp [Kirchhoff.parity,injection]
    exact probe_read injection readE pair_inj g (a.electric_pair p h m r y l n)
  obtain ⟨A,B,y,g,_,n⟩ := probe_graph MaxwellGroup.magnetic c k j
  have l : Kirchhoff.reverse A = -A := by
    apply Lp.ext
    filter_upwards [reverse_ae A,Lp.coeFn_neg A,g] with z i q u
    rw [i,q,Pi.neg_apply,u]
    ext w
    fin_cases w <;> simp [Kirchhoff.parity,MaxwellGroup.magnetic]
  exact probe_read MaxwellGroup.magnetic readB pair_readB g
    (a.magnetic_pair p h m (field_gauss v d.width d.length) r y l n g c k)

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
