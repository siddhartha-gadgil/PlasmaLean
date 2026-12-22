/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCommonField
public import PlasmaLean.Design.CircularMovingTravelChart

/-! # Complex cylindrical speeds uniform over small vacuum perturbations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PlasmaLean.Circular.Construction.Flow.Cauchy



namespace Travel

def rawSpeed (p : Point × Vector3) : Point :=
  let v := p.2
  let c := Complex.cos p.1.1
  let s := Complex.sin p.1.1
  let a := -s*v 0+c*v 1
  (1,(1+p.1.2.1)*(c*v 0+s*v 1)/a,(1+p.1.2.1)*v 2/a)

theorem rawSpeed_real (p : Input) (V : Space → Space) :
    rawSpeed (emb p, liftVector (V (point p))) = emb (1,speedOf V p.1 p.2) := by
  simp [rawSpeed,emb,embedPoint,liftVector,speedOf,angular,Axis.radial,point]

theorem rawSpeed_analytic {p : Input} {v : Space} (pos : 0 < angular p.1 v) :
    AnalyticAt ℂ rawSpeed (emb p, liftVector v) := by
  let q := (emb p,liftVector v)
  have co (i : Fin 3) : ContDiffAt ℂ ⊤ (fun y : Point × Vector3 => y.2 i) q :=
    (ContinuousLinearMap.proj i : Vector3 →L[ℂ] ℂ).contDiff.contDiffAt.comp q contDiffAt_snd
  have c : ContDiffAt ℂ ⊤ (fun y : Point × Vector3 => Complex.cos y.1.1) q := by fun_prop
  have s : ContDiffAt ℂ ⊤ (fun y : Point × Vector3 => Complex.sin y.1.1) q := by fun_prop
  have r := (c.mul (co 0)).add (s.mul (co 1))
  have a := (s.neg.mul (co 0)).add (c.mul (co 1))
  have nn : -Complex.sin q.1.1*q.2 0+Complex.cos q.1.1*q.2 1 ≠ 0 := by
    have k : (angular p.1 v : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    simpa [q,emb,liftVector,angular] using k
  have hx : ContDiffAt ℂ ⊤ (fun y : Point × Vector3 => 1+y.1.2.1) q := by fun_prop
  exact (contDiffAt_const.prodMk (((hx.mul r).div a nn).prodMk ((hx.mul (co 2)).div a nn))).analyticAt

def perturbed (W : Space → Space) (p : Point × Vector3) :=
  rawSpeed (p.1,vector (W ∘ point) p.1 + p.2)

theorem point_an (p : Input) : AnalyticAt ℝ point p :=
  (show ContDiffAt ℝ ⊤ point p by unfold point position circle; fun_prop).analyticAt

theorem perturbed_control {K : Set Input} {W : Space → Space} {U : Set Space}
    (cp : IsCompact K) (w : VacuumField U W) (inc : MapsTo point K U)
    (pos : ∀ p ∈ K, 0 < angular p.1 (W (point p))) :
    ∃ d M : ℝ, 0 < d ∧ 0 < M ∧ ∀ p ∈ K, ∀ z ∈ ball (emb p) d, ∀ v ∈ ball (0 : Vector3) d,
      AnalyticAt ℂ (perturbed W) (z,v) ∧ ‖perturbed W (z,v)‖ ≤ M := by
  let S := (fun p => (emb p,(0 : Vector3))) '' K
  have cs : IsCompact S := cp.image (by unfold emb embedPoint; fun_prop)
  let O := {q | AnalyticAt ℂ (perturbed W) q}
  have op : IsOpen O := isOpen_iff_mem_nhds.mpr fun _ h => AnalyticAt.eventually_analyticAt h
  have sub : S ⊆ O := by
    rintro _ ⟨p,hp,rfl⟩
    have a := (vector_spec ((w.analyticOnNhd _ (inc hp)).comp (point_an p))).1
    have raw : AnalyticAt ℂ rawSpeed (emb p, vector (W ∘ point) (emb p) + 0) := by
      rw [add_zero,vector_real]
      exact rawSpeed_analytic (pos _ hp)
    have fst : AnalyticAt ℂ (Prod.fst : Point × Vector3 → Point) (emb p,0) := analyticAt_fst
    have l : AnalyticAt ℂ (vector (W ∘ point) ∘ Prod.fst) (emb p,(0 : Vector3)) :=
      AnalyticAt.comp (f := Prod.fst) (x := (emb p,(0 : Vector3))) a fst
    exact raw.comp (x := (emb p,(0 : Vector3))) (f := fun q : Point × Vector3 => (q.1,vector (W ∘ point) q.1 + q.2)) (fst.prod (l.add analyticAt_snd))
  obtain ⟨d,pd,b⟩ := cs.exists_cthickening_subset_open op sub
  obtain ⟨M,bd⟩ := (cs.cthickening (r := d)).exists_bound_of_continuousOn
    (f := perturbed W) (fun _ h => (show AnalyticAt ℂ _ _ from b h).continuousAt.continuousWithinAt)
  refine ⟨d,max 1 M,pd,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro p hp z hz v hv
  have m : (z,v) ∈ cthickening d S := thickening_subset_cthickening _ _
    (mem_thickening_iff.mpr ⟨(emb p,0),mem_image_of_mem _ hp,by
      rw [Prod.dist_eq]; exact max_lt (mem_ball.mp hz) (mem_ball.mp hv)⟩)
  exact ⟨b m,(bd _ m).trans (le_max_right _ _)⟩

end Travel
end Persist
end PlasmaLean.Circular.Construction.Flow
