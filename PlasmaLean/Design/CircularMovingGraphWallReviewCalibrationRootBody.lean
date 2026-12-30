/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationZeros

/-! # Exact identification of the deformed solid and the entire transported sheet -/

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

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

namespace Geometry
open Audit.Custom

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {W P : Set Space}
    {b : Audit.Custom.Normal Ψ i} {g f : Label} {r s d : ℝ} {p q : Plane} {x : Space}

namespace Travel
variable {V : Space → Space} {Φ : Space ≃ₜ Space} {A : Space → ℝ} {K L t : ℝ}

def narrow (b : Audit.Custom.Normal Ψ i) (d : ℝ) :=
  {x | x ∈ strip b ∧ |distOut b x| < d}

theorem near_sheet (b : Audit.Custom.Normal Ψ i) (p : Plane) (h : 0 < d) :
    narrow b d ∈ 𝓝 (movedPoint Ψ i p) := by
  have m := strip_mem b p
  exact inter_mem ((strip_open b).mem_nhds m) ((coordinate _ m).continuousAt.abs.eventually
    (gt_mem_nhds (by simpa only [dist_zero,abs_zero] using h)))

theorem detectors (z : Solid Ψ i P) (v : Speed V K) (a : Gauge b A L d) (j : MapAt V s Φ)
    (k : L*(|s| * K) < d) (p : Plane) (hr : |r| ≤ d) :
    (line Ψ i (r,p) ∈ Φ '' P ↔ detector A Φ Ψ i p r < 0) ∧
    (line Ψ i (r,p) ∈ Φ '' range (movedPoint Ψ i) ↔ detector A Φ Ψ i p r = 0) := by
  have e (y : Space) (S : Set Space) : y ∈ Φ '' S ↔ Φ.symm y ∈ S := by
    rw [← Φ.injective.mem_set_image (a := Φ.symm y),Φ.apply_symm_apply]
  obtain ⟨u,w⟩ := a.agree p _ (a.near v j k p hr)
  rw [e,e,detector,w.self_of_nhds]
  obtain ⟨t,ht,q,x⟩ := form (subset_band b u)
  rw [← x,(coord_unique b ht q).1,mem_solid z b ht]
  refine ⟨Iff.rfl,?_,?_⟩
  · rintro ⟨m,y⟩
    rw [← zero Ψ i m] at y
    exact (unique b ht (by simpa using b.pos.le : |(0:ℝ)| ≤ b.width) y.symm).1
  intro m
  exact ⟨q,by rw [m,zero]⟩

theorem same_off (width : d < b.width) (m : Root b A Φ d g) (z : Solid Ψ i P)
    (x : Space) (n : x ∉ narrow b d) :
    x ∈ body P b g ↔ x ∈ P := by
  by_cases a : x ∈ b.band
  · obtain ⟨r,h,p,rfl⟩ := form a
    have v : d ≤ |r| := le_of_not_gt fun t => n
      ⟨⟨r,t.trans width,p,rfl⟩,by rwa [(coord_unique b h p).1]⟩
    rw [on_body m.small h,mem_solid z b h]
    have k := (m.fit p).trans_le v
    rcases le_total 0 r with e|e
    · rw [abs_of_nonneg e] at k
      exact iff_of_false (abs_lt.mp k).2.not_gt e.not_gt
    rw [abs_of_nonpos e] at k
    exact iff_of_true (by linarith [(abs_lt.mp k).1]) (by linarith [abs_nonneg (g p)])
  exact off_body a

theorem image_solid (z : Solid Ψ i P) (v : Speed V K) (a : Gauge b A L d)
    (j : MapAt V s Φ) (k : L*(|s| * K) < d) (n : |s| * K ≤ 1/8)
    (m : Root b A Φ d g) (away : ∀ x ∉ narrow b d, x ∈ Φ '' P ↔ x ∈ P) :
    Φ '' P = body P b g ∧ Φ '' range (movedPoint Ψ i) = graph Ψ i g := by
  have e : Φ '' P = body P b g := by
    ext x
    by_cases t : x ∈ narrow b d
    · obtain ⟨r,h,p,rfl⟩ := t.1
      have u := t.2
      rw [(coord_unique b h.le p).1] at u
      rw [(detectors z v a j k p u.le).1,on_body m.small h.le,← m.vanishes p]
      exact (a.strict v j k n p).lt_iff_lt (abs_le.mp u.le) (abs_le.mp (m.fit p).le)
    exact (away _ t).trans (same_off a.inside m z _ t).symm
  refine ⟨e,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
    apply frontier_subset z m.small
    rw [← e,frontier,(Φ.isOpenMap _ z.op).interior_eq,← Φ.image_closure,
      Set.mem_sdiff,Φ.injective.mem_set_image,Φ.injective.mem_set_image,z.cl]
    exact ⟨Or.inr (mem_range_self p),z.not_mem p⟩
  rintro _ ⟨p,rfl⟩
  exact (detectors z v a j k p (m.fit p).le).2.mpr (m.vanishes p)

end Travel

end Geometry

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
