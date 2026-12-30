/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditLabelPhase

/-! # Normalized winding of the actual clock faces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

open CoilControl

namespace ReferenceAudit

private theorem point_frame {K X Y : Map3} (ak : AnalyticOnNhd ℝ K univ)
    (imm : ∀ z, Function.Injective (fderiv ℝ K z))
    (ax : AnalyticOnNhd ℝ X univ) (ay : AnalyticOnNhd ℝ Y univ)
    (tx : ∀ z, ∃ v, fderiv ℝ K z v = X z) (ty : ∀ z, ∃ v, fderiv ℝ K z v = Y z)
    (nz : ∀ z, X z ≠ 0) (ind : ∀ z, ∀ l : ℝ, Y z ≠ l • X z) :
    WallFrame K X Y := by
  obtain ⟨U,au,u⟩ := wall_components ak imm ax tx
  obtain ⟨V,av,v⟩ := wall_components ak imm ay ty
  have ne (z) : U z ≠ 0 := by
    intro e
    exact nz z (by rw [← u,e,map_zero])
  have h (z) (l : ℝ) : V z ≠ l • U z := by
    intro e
    exact ind z l (by rw [← v,e,map_smul,u])
  refine ⟨U,V,au,av,u,v,fun z => frame_det (h z) (ne z),?_,
    fun _ cp => wall_frame cp au.continuous av.continuous (fun z _ => h z) (fun z _ => ne z)⟩
  intro d k x y z
  have r : fderiv ℝ K (z+d) = fderiv ℝ K z := by rw [← fderiv_comp_add_right,funext k]
  constructor
  · apply imm z
    rw [u,← r,u,x]
  · apply imm z
    rw [v,← r,v,y]

private theorem trace_frame {K X Y : Map3} {t x r β ω : ℝ}
    (ak : AnalyticOnNhd ℝ K univ) (imm : ∀ z, Function.Injective (fderiv ℝ K z))
    (ax : AnalyticOnNhd ℝ X univ)
    (vel : ∀ z, ∃ a : ℝ, 0 < a ∧ fderiv ℝ K z (ω,1) = a • X z)
    (tr : WindingTrace K X t x r β) (val : ∀ z, Y z = tr.X z)
    (ind : ∀ z, ∀ l : ℝ, Y z ≠ l • X z) :
    WallFrame K X Y := by
  refine point_frame ak imm ax (by rw [funext val]; exact tr.ax) ?_ ?_ ?_ ind
  · intro z
    obtain ⟨a,pa,e⟩ := vel z
    exact ⟨a⁻¹ • (ω,1),by rw [map_smul,e,inv_smul_smul₀ pa.ne']⟩
  · intro z
    obtain ⟨v,w,_,e,_⟩ := tr.flow z
    exact ⟨(v,w),e.trans (val z).symm⟩
  · intro z hz
    obtain ⟨a,_,e⟩ := vel z
    have h : (ω,1) = (0 : Plane) := imm z (by simpa [hz] using e)
    simpa using congrArg Prod.snd h

variable {R z : ℝ → ℝ → ℝ} {V : Set Space} {X Y : Space → Space}
  {t x r β ω : ℝ} {j : CurvedFace}

theorem frame_independent (j : CurvedFace) (q : Plane) (l : ℝ) :
    j.Y (j.toTestFace.map q) ≠ l • j.X (j.toTestFace.map q) := by
  obtain ⟨U,V,_,_,u,v,det,_⟩ := j.frame
  intro eq
  have e : V q = l • U q := j.emb.immersion q (by rw [map_smul,u,v]; exact eq)
  apply det q
  rw [e]
  simp only [InvariantGraph.area,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

/-- Transfer the calibration to the actual chart used in the coercivity argument,
even if its origin was chosen independently of the inverse of the pressure lift. -/
theorem normalized_face (lab : Normalized R z) (pos : ∀ a u, 0 < R a u)
    (emb : EmbeddedTorus R z) (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (ax : AnalyticOnNhd ℝ (X ∘ torusMap R z) univ)
    (vel : ∀ q, ∃ a : ℝ, 0 < a ∧ fderiv ℝ (torusMap R z) q (ω,1) = a • X (torusMap R z q))
    (tr : WindingTrace (torusMap R z) (X ∘ torusMap R z) t x r β)
    (pr : 0 < r) (ix : Irrational x) (val : ∀ q, Y (torusMap R z q) = tr.X q)
    (vac : VacuumField V Y) (sub : range (torusMap R z) ⊆ V)
    (jx : j.X = X) (jy : j.Y = Y) (jw : j.ω = x) (pj : ∀ a u, 0 < j.R a u)
    (ran : range j.toTestFace.map = range (torusMap R z)) : Normalized j.R j.z := by
  have frame : WallFrame (torusMap R z) (X ∘ torusMap R z) (Y ∘ torusMap R z) := by
    refine trace_frame ak emb.immersion ax vel tr val ?_
    intro q l
    obtain ⟨a,ea⟩ := ran.symm.subset (mem_range_self q)
    have h := frame_independent j a l
    rw [ea,jx,jy] at h
    exact h
  obtain ⟨f,hf,g,ag,right,left,mp⟩ := straight_face_lift emb ak ax tr pr ix val frame
  obtain ⟨i,rfl,_,hy,hw,_,ri⟩ := hf.curve pr
  obtain ⟨px,pu⟩ := jump_inverse_periods tr left right
  obtain ⟨n,p⟩ := lab.identify (A := i.R) (c := i.z)
    (continuousOn_univ.mp ag.continuousOn) px pu mp
  exact normalized_clock (i := i.toClockFace) (j := j.toClockFace) n (p pos) pj
    (hy.symm ▸ vac) (ri.subset.trans sub) (ran.trans ri.symm)
    (jy.trans hy.symm) (jw.trans hw.symm)
end ReferenceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
