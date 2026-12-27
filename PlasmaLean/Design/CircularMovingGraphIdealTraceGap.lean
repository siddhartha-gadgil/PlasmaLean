/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphNearTraces
public import PlasmaLean.Design.CircularMovingSynthesisJoint
public import PlasmaLean.Design.CircularMovingGraphLayerCore

/-! # Uniform transversality on both realized interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric
open CoilControl SmoothBoundary Frequency CurvedFace

/-- Uniform lower bound on the two-column physical trace matrix. -/
def TraceGap (A B : Map3) (c : ℝ) :=
  ∀ q (u : Plane), c * ‖u‖ ≤ ‖u.1 • A q + u.2 • B q‖

private theorem combo_ne {U V u : Plane} (det : InvariantGraph.area U V ≠ 0)
    (nz : u ≠ 0) : u.1 • U + u.2 • V ≠ 0 := by
  intro eq
  have e₁ := congrArg Prod.fst eq
  have e₂ := congrArg Prod.snd eq
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Prod.fst_zero,Prod.snd_zero,
    smul_eq_mul] at e₁ e₂
  apply nz
  ext
  · apply (mul_eq_zero.mp (show u.1 * InvariantGraph.area U V = 0 from ?_)).resolve_right det
    unfold InvariantGraph.area
    linear_combination V.2 * e₁ - V.1 * e₂
  · apply (mul_eq_zero.mp (show u.2 * InvariantGraph.area U V = 0 from ?_)).resolve_right det
    unfold InvariantGraph.area
    linear_combination U.1 * e₂ - U.2 * e₁


private theorem unit_pos (i : CurvedFace) (q u : Plane) (un : ‖u‖ = 1) :
    0 < ‖u.1 • i.X (i.toTestFace.map q) + u.2 • i.Y (i.toTestFace.map q)‖ := by
  have det : InvariantGraph.area (i.U q) (i.V q) ≠ 0 :=
    i.frame.choose_spec.choose_spec.2.2.2.2.1 q
  have nz : u ≠ 0 := norm_ne_zero_iff.mp (by rw [un]; norm_num)
  apply norm_pos_iff.mpr
  rw [← i.components.1 q,← i.components.2 q,← map_smul,← map_smul,← map_add]
  intro z
  exact combo_ne det nz (i.emb.immersion q (z.trans (map_zero _).symm))


private theorem compact_gap {f : Plane × Plane → ℝ} (cf : Continuous f)
    (pos : ∀ q (u : Plane), ‖u‖ = 1 → 0 < f (q,u)) :
    ∃ c : ℝ, 0 < c ∧ ∀ q ∈ angularCell, ∀ u : Plane, ‖u‖ = 1 → c < f (q,u) := by
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  have ne : angularCell.Nonempty :=
    ⟨(0,0),left_mem_Icc.mpr two_pi_pos.le,left_mem_Icc.mpr two_pi_pos.le⟩
  obtain ⟨⟨q,u⟩,m,lo⟩ := (cp.prod (isCompact_sphere (0:Plane) 1)).exists_isMinOn
    (ne.prod (NormedSpace.sphere_nonempty.mpr zero_le_one)) cf.continuousOn
  have un : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp m.2
  have pf : 0 < f (q,u) := pos q u un
  refine ⟨f (q,u)/2,half_pos pf,?_⟩
  intro y hy v hv
  exact (half_lt_self pf).trans_le (lo (show (y,v) ∈ angularCell ×ˢ sphere (0:Plane) 1 from
    ⟨hy,mem_sphere_zero_iff_norm.mpr hv⟩))


private def combo (A B : Map3) (p : Plane × Plane) :=
  ‖p.2.1 • A p.1 + p.2.2 • B p.1‖

private theorem spectral_joint : Continuous (Function.uncurry evaluated) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp
    (f := fun (x : VectorModes × Plane) j => synthesis 18 (x.1 j) x.2)
  apply continuous_pi
  intro j
  have g : Continuous (fun x : VectorModes × Plane => (x.1 j,x.2)) :=
    ((continuous_apply j).comp continuous_fst).prodMk continuous_snd
  exact (synthesis_joint (s := 18) (m := 0) (by norm_num)).continuous.comp g

private theorem gap_of_cell (A B : VectorModes) {c : ℝ}
    (gap : ∀ q ∈ angularCell, ∀ u : Plane, ‖u‖ = 1 → c < combo (evaluated A) (evaluated B) (q,u)) :
    TraceGap (evaluated A) (evaluated B) c := by
  intro q u
  by_cases e : u = 0
  · simp [e]
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos q.1 0
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos q.2 0
  rw [zero_add] at hm hn
  let p : Plane := (q.1 - m • (2*π), q.2 - n • (2*π))
  have eq : p + (2*π*m,2*π*n) = q := by ext <;> simp [p,zsmul_eq_mul,mul_comm]
  have per (X : VectorModes) : evaluated X p = evaluated X q := by
    have a (z : Plane) : evaluated X (z+(2*π,0)) = evaluated X z := by
      rw [show z + (2*π,0) = (z.1+2*π,z.2) by ext <;> simp]
      ext j
      exact (synthesis_periodic (s := 18) (X j)).first z.1 z.2
    have b (z : Plane) : evaluated X (z+(0,2*π)) = evaluated X z := by
      rw [show z + (0,2*π) = (z.1,z.2+2*π) by ext <;> simp]
      ext j
      exact (synthesis_periodic (s := 18) (X j)).second z.1 z.2
    have t := periodic_add_int a b p m n
    rw [eq] at t
    exact t.symm
  have h := gap p ⟨Ico_subset_Icc_self hm,Ico_subset_Icc_self hn⟩
    (‖u‖⁻¹ • u) (norm_smul_inv_norm e)
  change c < ‖(‖u‖⁻¹*u.1) • evaluated A p + (‖u‖⁻¹*u.2) • evaluated B p‖ at h
  rw [per,per,mul_smul,mul_smul,← smul_add,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),inv_mul_eq_div] at h
  exact ((lt_div_iff₀ (norm_pos_iff.mpr e)).mp h).le



private theorem tube_gap {X : Type} [TopologicalSpace X] (F : X × Plane × Plane → ℝ)
    (cont : Continuous F) {c : ℝ} {z₀ : X}
    (base : ∀ q ∈ angularCell, ∀ u : Plane, ‖u‖ = 1 → c < F (z₀,q,u)) :
    ∀ᶠ z in 𝓝 z₀, ∀ q ∈ angularCell, ∀ u : Plane, ‖u‖ = 1 → c < F (z,q,u) := by
  have sub : {z₀} ×ˢ (angularCell ×ˢ sphere (0:Plane) 1) ⊆ {z | c < F z} := by
    rintro ⟨z,q,u⟩ ⟨hz,hq,hu⟩
    change z = z₀ at hz
    subst z
    exact base q hq u (mem_sphere_zero_iff_norm.mp hu)
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  obtain ⟨U,V,ou,_,su,sv,inc⟩ := generalized_tube_lemma isCompact_singleton
    (cp.prod (isCompact_sphere (0:Plane) 1)) (isOpen_lt continuous_const cont) sub
  filter_upwards [ou.mem_nhds (su (mem_singleton _))] with z hz q hq u hu
  exact inc (show (z,q,u) ∈ U ×ˢ V from ⟨hz,sv ⟨hq,mem_sphere_zero_iff_norm.mpr hu⟩⟩)

private def spectralCombo (z : (VectorModes × VectorModes) × Plane × Plane) :=
    combo (evaluated z.1.1) (evaluated z.1.2) z.2

private theorem combo_cont : Continuous spectralCombo := by
  have l : Continuous (fun z : (VectorModes × VectorModes) × Plane => (z.1.1,z.2)) :=
    continuous_fst.fst.prodMk continuous_snd
  have r : Continuous (fun z : (VectorModes × VectorModes) × Plane => (z.1.2,z.2)) :=
    continuous_fst.snd.prodMk continuous_snd
  have g : Continuous (fun p : (VectorModes × VectorModes) × Plane × Plane => (p.1,p.2.1)) :=
    continuous_fst.prodMk continuous_snd.fst
  have a := (spectral_joint.comp l).comp g
  have b := (spectral_joint.comp r).comp g
  simp only [Function.comp_def, Function.uncurry] at a b
  exact ((continuous_snd.snd.fst.smul a).add (continuous_snd.snd.snd.smul b)).norm

private theorem gap_open (A B : VectorModes) (c : ℝ)
    (base : ∀ q ∈ angularCell, ∀ u : Plane, ‖u‖ = 1 → c < combo (evaluated A) (evaluated B) (q,u)) :
    ∀ᶠ z in 𝓝 (A,B), TraceGap (evaluated z.1) (evaluated z.2) c := by
  have d := tube_gap spectralCombo combo_cont (c := c) (z₀ := (A,B)) base
  exact d.mono fun z hz => gap_of_cell z.1 z.2 hz

private theorem gap_near (i : CurvedFace) :
    ∃ c : ℝ, 0 < c ∧ ∀ A B : VectorModes,
      (∀ q, evaluated A q = i.X (i.toTestFace.map q)) →
      (∀ q, evaluated B q = i.Y (i.toTestFace.map q)) →
      ∀ᶠ z in 𝓝 (A,B), TraceGap (evaluated z.1) (evaluated z.2) c := by
  have cf : Continuous (combo (i.X ∘ i.toTestFace.map) (i.Y ∘ i.toTestFace.map)) := by
    unfold combo
    exact ((continuous_snd.fst.smul (i.ax.continuous.comp continuous_fst)).add
      (continuous_snd.snd.smul (i.ay.continuous.comp continuous_fst))).norm
  obtain ⟨c,pc,base⟩ := compact_gap cf (unit_pos i)
  refine ⟨c,pc,?_⟩
  intro A B ea eb
  have ea' : evaluated A = i.X ∘ i.toTestFace.map := funext ea
  have eb' : evaluated B = i.Y ∘ i.toTestFace.map := funext eb
  apply gap_open
  rw [ea',eb']
  exact base

/-- Both trace pairs satisfy a common quantitative non-collinearity bound
throughout a neighborhood allowed in the coil realization theorem. -/
theorem near_trace_gap (i o : CurvedFace) :
    ∃ c : ℝ, 0 < c ∧ NearTraces i o {z |
      TraceGap (evaluated z.2.1) (evaluated z.2.2.1) c ∧
      TraceGap (evaluated z.2.2.2.1) (evaluated z.2.2.2.2) c} := by
  obtain ⟨r,pr,inner⟩ := gap_near i
  obtain ⟨s,ps,outer⟩ := gap_near o
  refine ⟨min r s,lt_min pr ps,?_⟩
  intro A B C D a b c d
  have l : Continuous (fun z : TraceTuple => (z.2.1,z.2.2.1)) :=
    continuous_snd.fst.prodMk continuous_snd.snd.fst
  have w : Continuous (fun z : TraceTuple => z.2.2.2) := continuous_snd.snd.snd
  let z : TraceTuple := (0,A,B,C,D)
  change ∀ᶠ y in 𝓝 z, _
  filter_upwards [l.continuousAt (x := z) (inner A B a b),
    w.continuousAt (x := z) (outer C D c d)] with y hy hz
  exact ⟨fun q u => (mul_le_mul_of_nonneg_right (min_le_left r s) (norm_nonneg u)).trans
    (hy q u),fun q u => (mul_le_mul_of_nonneg_right (min_le_right r s) (norm_nonneg u)).trans
    (hz q u)⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
