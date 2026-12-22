/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingAlign
public import PlasmaLean.Design.CircularMovingBranch

/-! # Exact phase of the central launch in the reference chart -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PhaseData Stress

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space} {σ c τ β x : ℝ}
  {f : ℝ → ℝ} {r : ℝ} {H : ℝ ≃o ℝ} {d : SectionWitness F R z ι}

open CoilControl

open RotationSeries

private theorem constant_turn {D : ℝ → ℝ} (cd : Continuous D)
    (deck : ∀ t, ∃ k : ℤ, D t = k • (2*π)) : ∀ t, D t = D 0 := by
  have gap (t) (ne : D t ≠ D 0) : 2*π ≤ |D t-D 0| := by
    obtain ⟨k,hk⟩ := deck t
    obtain ⟨l,hl⟩ := deck 0
    have nz : k-l ≠ 0 := sub_ne_zero.mpr (fun e => ne (by rw [hk,hl,e]))
    have one : (1:ℝ) ≤ |((k-l:ℤ):ℝ)| := by exact_mod_cast Int.one_le_abs nz
    rw [hk,hl,← sub_smul,zsmul_eq_mul,abs_mul,abs_of_pos two_pi_pos]
    exact le_mul_of_one_le_left two_pi_pos.le one
  intro t
  by_contra ne
  have m : π ∈ Icc |D 0-D 0| |D t-D 0| :=
    ⟨by simp [pi_pos.le],by linarith [gap t ne,pi_pos]⟩
  obtain ⟨u,hu⟩ := intermediate_value_univ 0 t (cd.sub continuous_const).abs m
  change |D u - D 0| = π at hu
  have neq : D u ≠ D 0 := by intro e; simp [e,pi_pos.ne] at hu
  linarith [gap u neq,pi_pos]

theorem center_formula (d : SectionWitness F R z ι) (inside : ∀ u, d.Z u ∈ F.LaunchDomain)
    (h : IrrationalTorus p R z ι) (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    {G : Map3} {t r₀ : ℝ} (a : WindingTrace (torusMap R z) G t x r₀ β) (pr : 0 < r₀)
    (vac : VacuumField V B) (cov : range (torusMap R z) ⊆ V)
    (val : ∀ q, B (torusMap R z q) = a.X q)
    {g : Label} (ag : AnalyticOnNhd ℝ g univ) (right : ∀ q : Plane, a.A (g q,q.2) = q.1)
    (left : ∀ q : Plane, g (a.A q,q.2) = q.1)
    (irr : Irrational (offset d x / (2*π))) (br : MovingBranch d V B f H r σ τ x β)
    (ps : 0 < r) (sub : band f r ⊆ strip d) {j : ℝ → Plane} {α : ℝ}
    (cj : Continuous j) (ins : ∀ t, j t ∈ strip d) (phase : ∀ t, d.chart.C (j t) = d.Z (t+α)) :
    ∃ θ c : ℝ, ∀ t, (H t,f (H t)) = j (-g (-t+θ,0)-α) + (c,0) := by
  obtain ⟨_,rz,cz,pz,ret,_⟩ := br
  obtain ⟨θ,eq⟩ := swept_phase d inside h ak a pr vac cov val ag right left irr cz pz rz ret
  let J := fun u : ℝ => j (-g (-u+θ,0)-α)
  let D := fun u : ℝ => H u - (J u).1
  have cg : Continuous g := ag.continuous
  have cJ : Continuous J := cj.comp ((cg.comp ((continuous_id.neg.add continuous_const).prodMk continuous_const)).neg.sub continuous_const)
  have cd : Continuous D := H.continuous.sub cJ.fst
  have slice_eq (s : ℝ) : slice R z (s,0) = d.Z (-s) := by
    have ht : (0:ℝ) ∈ Ioo (-(2*π)) (2*π) := ⟨neg_neg_of_pos two_pi_pos,two_pi_pos⟩
    have init : F.u (d.Z (-s)) 0 = d.Z (-s) := (interior_subset (inside (-s))).1
    simp [slice,d.radial,d.height,d.turn.chart _ _ ht,init]
  have deck (u : ℝ) : ∃ k : ℤ, (H u,f (H u)) = J u + k • ((2*π,0):Plane) := by
    apply chart_deck d (sub (by simp [band,ps])) (ins _)
    rw [phase,sub_add_cancel]
    exact (eq u).trans (slice_eq _)
  have const := constant_turn cd (by
    intro u
    obtain ⟨k,e⟩ := deck u
    refine ⟨k,?_⟩
    have a := congrArg Prod.fst e
    simp only [Prod.fst_add,Prod.smul_fst] at a
    exact sub_eq_iff_eq_add'.mpr a)
  refine ⟨θ,D 0,fun u => Prod.ext ?_ ?_⟩
  · exact sub_eq_iff_eq_add'.mp (const u)
  obtain ⟨k,e⟩ := deck u
  change f (H u) = (J u + (D 0,0)).2
  simpa using congrArg Prod.snd e

end Persist
end PlasmaLean.Circular.Construction.Flow
