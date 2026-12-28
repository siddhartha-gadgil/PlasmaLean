/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallParam
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticNarrow

/-! # Continuity of the trace comparison under coil selection -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

open CoilControl


namespace Persist.GraphMetric.Conduction
open scoped NNReal
open CurvedFace Frequency CoilControl.SmoothBoundary AmbientShift TraceProduct
open scoped RealInnerProductSpace ContDiff


private theorem evaluate_on_cell (q : Plane) :
    ∃ p ∈ angularCell, ∀ X : VectorModes, evaluated X p = evaluated X q := by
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
  exact ⟨p,⟨Ico_subset_Icc_self hm,Ico_subset_Icc_self hn⟩,per⟩


private theorem on_square {Vd E : Type} [TopologicalSpace Vd] [NormedAddCommGroup E] (ev : Vd → Plane → E)
    (j : Continuous (Function.uncurry ev))
    (cell : ∀ q, ∃ p ∈ angularCell, ∀ X, ev X p = ev X q) {l δ : ℝ} {u : Plane} {B G : Vd}
    (k : ∀ z, (l*‖ev G z‖)^2 < (l*‖ev B u‖)^2 + δ) :
    ∀ᶠ v in 𝓝 (B,G), ∀ q, (l*‖ev v.2 q‖)^2 <
      (l*‖ev v.1 u‖)^2 + δ := by
  let f (x : (Vd × Vd) × Plane) := (l*‖ev x.1.2 x.2‖)^2
  let h (x : (Vd × Vd) × Plane) := (l*‖ev x.1.1 u‖)^2 + δ
  have right := j.comp (f := fun x : (Vd × Vd) × Plane => (x.1.2,x.2))
    (continuous_fst.snd.prodMk continuous_snd)
  have left := j.comp (f := fun x : (Vd × Vd) × Plane => (x.1.1,u))
    (continuous_fst.fst.prodMk (continuous_const (y:=u)))
  have cf0 := ((continuous_const (y:=l)).mul right.norm).pow 2
  have ch0 := (((continuous_const (y:=l)).mul left.norm).pow 2).add
    (continuous_const (y:=δ))
  have cf : Continuous f := cf0
  have ch : Continuous h := ch0
  have sub : {(B,G)} ×ˢ angularCell ⊆ {x | f x < h x} := by
    rintro ⟨a,q⟩ ⟨rfl : a = (B,G),_⟩
    exact k q
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  obtain ⟨U,V,op,_,su,sv,inc⟩ := generalized_tube_lemma isCompact_singleton cp
    (isOpen_lt cf ch) sub
  filter_upwards [op.mem_nhds (su (mem_singleton (B,G)))] with z hz q
  obtain ⟨p,hp,e⟩ := cell q
  rw [← e z.2]
  exact inc (show (z,p) ∈ U ×ˢ V from ⟨hz,sv hp⟩)

/-- Small changes to the vector modes preserve a strict comparison
on the compact angular square, hence on the whole surface. -/
theorem compare_near {i o : CurvedFace} {l δ : ℝ} {u : Plane}
    (k : ∀ z : Plane, (l*‖o.X (o.toTestFace.map z)‖)^2 <
      (l*‖i.Y (i.toTestFace.map u)‖)^2 + δ) :
    NearTraces i o {t | ∀ q, (l*‖evaluated t.2.2.2.1 q‖)^2 <
      (l*‖evaluated t.2.2.1 u‖)^2 + δ} := by
  intro A B G F _ b g _
  have j : ContinuousAt (fun t : TraceTuple => (t.2.2.1,t.2.2.2.1)) (0,A,B,G,F) :=
    continuousAt_snd.snd.fst.prodMk continuousAt_snd.snd.snd.fst
  have a := on_square evaluated evaluated_joint.continuous evaluate_on_cell (l:=l) (δ:=δ) (u:=u) (B:=B) (G:=G)
    (fun z => by rw [g,b]; exact k z)
  exact j.tendsto.eventually a

end Persist.GraphMetric.Conduction
end PlasmaLean.Circular.Construction.Flow
