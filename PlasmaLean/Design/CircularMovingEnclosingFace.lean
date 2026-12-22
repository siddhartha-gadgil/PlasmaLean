/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingDoublePotential

/-! # Auxiliary straight frames on analytic enclosing surfaces -/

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

open PhaseData Stress RotationSeries
open scoped Classical

theorem enclosing_face {R z : ℝ → ℝ → ℝ} (e : EmbeddedTorus R z)
    (an : AnalyticOnNhd ℝ (torusMap R z) univ)
    (ne : (core R z).Nonempty) (cp : IsCompact (closure (core R z))) :
    ∃ i : CurvedFace, i.R = R ∧ i.z = z ∧ i.Outward (core R z) := by
  let K := torusMap R z
  have lift (v : Plane) : ∃ X : Space → Space, AnalyticOnNhd ℝ (X ∘ K) univ ∧
      ∀ q, fderiv ℝ K q v = X (K q) := by
    let X := fun x => fderiv ℝ K (Function.invFun K x) v
    have same (q) : fderiv ℝ K q v = X (K q) := by
      obtain ⟨m,n,h⟩ := e.injective q (Function.invFun K (K q))
        (Function.invFun_eq ⟨q,rfl⟩).symm
      have per (t) : K (t+(2*π*m,2*π*n)) = K t :=
        periodic_add_int e.periodicTorus.torusMap_add_θ e.periodicTorus.torusMap_add_φ t m n
      unfold X
      rw [h,← fderiv_comp_add_right,funext per]
    refine ⟨X,?_,same⟩
    have eq : X ∘ K = fun q => fderiv ℝ K q v := (funext same).symm
    rw [eq]
    exact fun q h => ((ContinuousLinearMap.apply ℝ Space v).analyticAt (fderiv ℝ K q)).comp (f := fderiv ℝ K) (an q h).fderiv
  let u : Plane := (1,0)
  let v : Plane := (Real.sqrt 2,1)
  obtain ⟨X,ax,hx⟩ := lift u
  obtain ⟨Y,ay,hy⟩ := lift v
  have no (l : ℝ) : v ≠ l • u := by simp [v,u]
  have nu : u ≠ 0 := by simp [u]
  have wall : WallFrame K (X ∘ K) (Y ∘ K) :=
    ⟨fun _ => u,fun _ => v,fun _ _ => analyticAt_const,fun _ _ => analyticAt_const,
      hx,hy,fun _ => frame_det no nu,fun _ _ _ _ _ => ⟨rfl,rfl⟩,
      fun _ c => wall_frame c continuous_const continuous_const (fun _ _ => no) (fun _ _ => nu)⟩
  let f : ClockFace := ⟨⟨R,z,X,Y,Real.sqrt 2,irrational_sqrt_two,e,an,ax,ay,wall⟩,
    fun _ => 1,fun _ _ => analyticAt_const,1,one_pos,fun _ => le_rfl,fun q => by
      rw [one_smul]; exact hy q⟩
  obtain ⟨i,eq⟩ := f.curve
  have ran : range i.toTestFace.map = range K := by
    rw [show i.toTestFace = f.toTestFace from congrArg ClockFace.toTestFace eq]
    rfl
  obtain ⟨j,hj,out⟩ := i.oriented e ran ne cp
  exact ⟨j,congrArg (fun a : ClockFace => a.R) (hj.trans eq),
    congrArg (fun a : ClockFace => a.z) (hj.trans eq),out⟩

end Persist
end PlasmaLean.Circular.Construction.Flow
