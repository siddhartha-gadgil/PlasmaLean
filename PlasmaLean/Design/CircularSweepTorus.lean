/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSweepAnalytic

/-! # Embedded analytic field tori from lifted invariant curves -/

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

def SweptTorus (V : Set Space) (B : Space → Space) (Z : ℝ → Plane) (ω : ℝ) (k : ℤ) :=
  let Y := suspend (track B) Z (ω/(2*π))
  let R := fun x t : ℝ => 1+(Y (k*t-x) t).1
  let z := fun x t : ℝ => (Y (k*t-x) t).2
  Irrational ((k:ℝ)-ω/(2*π)) ∧
    (∀ L : ℝ, 0 < L → FieldTorus (L • B) R z (k-ω/(2*π))) ∧
    InjectiveModPeriods R z ∧ Topology.IsClosedEmbedding (torusEmb R z) ∧ EmbeddedTorus R z ∧
    AnalyticOnNhd ℝ (torusMap R z) univ ∧ range (torusMap R z) ⊆ V

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space} {σ c ω : ℝ} {S : Set Plane}
  {Y : ℝ → Plane} (d : SectionWitness F R z ι)

theorem sweep_torus (vac : VacuumField V B) (op : IsOpen S)
    (ok : ∀ q ∈ S, Travels V B (2*π) (d.chart.C q) ∧ Twists d (back B (2*π)) σ c q)
    {H I : ℝ → ℝ} {a : ℝ} (curve : LiftCurve (lifted d (back B (2*π))) H I ω a Y)
    (ins : ∀ x, Y x ∈ S) (irr : Irrational (ω/(2*π))) :
    SweptTorus V B (d.chart.C ∘ Y) ω d.k := by
  obtain ⟨ay,deg,low,rot,_⟩ := curve
  have sw := sweep_launch d vac op ok ay ins rot
  let Z := d.chart.C ∘ Y
  let α := ω/(2*π)
  let U := suspend (track B) Z α
  have mem (x) := (ok _ (ins x)).2.1
  have tr (x) : Travels V B (2*π) (Z x) := (ok _ (ins x)).1
  have pz : Function.Periodic Z (2*π) := fun x => by
    simp only [Z,Function.comp_apply,deg,(chart_periodic d _).1]
  have px (x φ : ℝ) : U (x+2*π) φ = U x φ := by
    unfold U suspend
    rw [add_sub_right_comm,pz]
  have mono : StrictMono (fun t => (Y t).1) :=
    strictMono_of_deriv_pos fun t => lt_of_lt_of_le (by norm_num) (low t)
  have inj (x y t : ℝ) (eq : U x t = U y t) : ∃ n : ℤ, x = y + n • (2*π) := by
    let i := x-turnAngle t*α
    let j := y-turnAngle t*α
    have lab := track_injective vac (tr i) (tr j) (Ioo_subset_Icc_self (turn_open t)) eq
    obtain ⟨n,hn⟩ := chart_deck d (mem i) (mem j) lab
    have per : Function.Periodic (fun u => (Y u).1-u) (2*π) := by
      intro u
      simp [deg]
    have pn := per.zsmul n j
    have ex : (Y i).1 = (Y (j+n • (2*π))).1 := by
      rw [hn]
      simp only [Prod.fst_add,Prod.smul_fst]
      linarith
    have ij : i = j+n • (2*π) := mono.injective ex
    unfold i j at ij
    exact ⟨n,by linarith⟩
  obtain ⟨pr,inside,ang⟩ := sweep_properties (α := α) vac tr (fun x => chart_positive d (mem x))
  obtain ⟨ir,tor,ip,cl,emb⟩ := sweep_relabel (Y := U) vac inside irr d.k sw.analytic.contDiff
    px (suspend_period _ _ _) pr ang inj sw.deriv
  refine ⟨ir,tor,ip,cl,emb,sw.analytic_torus d.k,?_⟩
  rintro _ ⟨⟨x,t⟩,rfl⟩
  change cylPoint (1+(U (d.k*t-x) t).1) t (U (d.k*t-x) t).2 ∈ V
  rw [cyl_position]
  exact inside _ _

end Persist

end PlasmaLean.Circular.Construction.Flow
