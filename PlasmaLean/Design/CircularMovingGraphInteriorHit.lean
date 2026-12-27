/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorCone

/-! # Uniform intersection estimates for the moving interior KAM problem -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.InteriorSeed

open RotationSeries

variable {p : Poly} (s : InteriorSeed p)

/-- The same closeness threshold and Lipschitz constant work for all fields. -/
def HitBound (T : Plane → Plane) (H I : ℝ → ℝ) (δ L : ℝ) : Prop :=
  ∀ (P : Angles → Angles) (X : ℂ → Angles),
    (∀ q, P (embedPoint q) = embedPoint (T q)) →
    (∀ t : ℝ, AnalyticAt ℂ X t) → (∀ t : ℝ, RealPair (X t)) →
    (∀ z, X (z+2*π) = X z + ((2*π,0):Angles)) →
    CloseGraph X H I δ → ∀ Ω, GraphTrace P X Ω L

theorem uniform_intersection (vac : VacuumField domain (target p))
    {H I : ℝ → ℝ} (ah : AnalyticOnNhd ℝ H univ) (ai : AnalyticOnNhd ℝ I univ)
    (pi : Function.Periodic I (2*π)) (low : ∀ t, deriv H t ∈ Icc (1/4:ℝ) 3)
    (my : ∀ t, (H t,I t) ∈ strip s.d)
    (launch : ∀ t, s.d.chart.C (H t,I t) ∈ range s.d.Z)
    (rot : ∀ t, s.d.chart.R (H t,I t) = (H (t+s.d.Ω),I (t+s.d.Ω)))
    {a : ℝ} (la : s.Launched a) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧ ∀ᶠ B in fields (target p) s.region,
      ReturnDisk B a → s.Dynamics B → HitBound (s.lift B) H I δ L := by
  let Y := fun t => (H t,I t)
  have ay : AnalyticOnNhd ℝ Y univ := fun t _ => (ah t trivial).prod (ai t trivial)
  have der (t) : deriv Y t = (deriv H t,deriv I t) :=
    ((ah t trivial).differentiableAt.hasDerivAt.prodMk
      (ai t trivial).differentiableAt.hasDerivAt).deriv
  obtain ⟨δ,pδ,ev⟩ := s.uniform_hit vac ay.contDiff my launch rot
    (fun t => by rw [der]; exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) (low t).1) la
  obtain ⟨N,high⟩ := height_bound ai pi
  have pn := (abs_nonneg _).trans (high 0)
  refine ⟨min δ (1/8),(N+1)/(1/8),by positivity,by positivity,?_⟩
  filter_upwards [ev] with B hit disk dyn P X agree an re per close
  obtain ⟨cz,dz,_⟩ := trace_regular (fun t => (an t).differentiableAt) an per
  have near := trace_close an per close
  obtain ⟨lo,up⟩ := trace_bounds an per close low high (min_le_right _ _)
  obtain ⟨mz,meet⟩ := hit disk dyn _ cz dz (fun t => lt_of_lt_of_le (by norm_num) (lo t))
    (fun t => by
      rw [der]
      exact ⟨(near t).1.trans (min_le_left _ _),(near t).2.trans (min_le_left _ _)⟩)
  have diff := cz.differentiable (by norm_num)
  refine hit_trace (H := fun t => (traceReal X t).1) (I := fun t => (traceReal X t).2)
    diff.fst diff.snd (fun t => congrArg Prod.fst (dz t))
    (fun t => by simpa using congrArg Prod.snd (dz t)) ?_ (by norm_num) (by positivity)
    lo up (fun t => (re t).embed) agree meet
  intro t
  have h := s.ins (mz t)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,left,right,_⟩ := s.d.polar
  simp only [strip,left,right,mem_ofPred_eq,mem_Ioo] at h
  exact ⟨h.1.le,h.2.le⟩


/-- The unperturbed conjugacy serves as a common analytic trial. Its own
invariance is used only for the reference field. -/
theorem intersection_trial (vac : VacuumField domain (target p))
    {a : ℝ} (la : s.Launched a) :
    ∃ (H I : ℝ → ℝ) (α δ L : ℝ), AnalyticOnNhd ℝ H univ ∧ AnalyticOnNhd ℝ I univ ∧
      (∀ t, H (t+2*π) = H t + 2*π) ∧ Function.Periodic I (2*π) ∧
      (∀ t, deriv H t ∈ Icc (1/2:ℝ) (3/2)) ∧ (∀ t, I t = s.f (H t)) ∧
      (∀ t, s.d.chart.C (H t,I t) = s.d.Z (t+α)) ∧
      (∀ t, s.d.chart.R (H t,I t) = (H (t+s.d.Ω),I (t+s.d.Ω))) ∧
      0 < δ ∧ 0 ≤ L ∧ ∀ᶠ B in fields (target p) s.region,
        ReturnDisk B a → s.Dynamics B → HitBound (s.lift B) H I δ L := by
  obtain ⟨_,_,_,_,g,α,ins,rot,phase,an⟩ := phased s.d
  have ah : AnalyticOnNhd ℝ (fun t => g.H t) univ := fun t _ => analyticAt_fst.comp (an t trivial)
  have ai : AnalyticOnNhd ℝ (fun t => (g.X t).2) univ := fun t _ => analyticAt_snd.comp (an t trivial)
  have per : Function.Periodic (fun t => (g.X t).2) (2*π) := by
    intro t
    simp [InvariantGraph.X,g.periodic t]
  have launch (t) : s.d.chart.C (g.X t) ∈ range s.d.Z := ⟨_,(phase t).symm⟩
  have low (t) : deriv (fun u => g.H u) t ∈ Icc (1/4:ℝ) 3 :=
    ⟨(by norm_num : (1/4:ℝ) ≤ 1/2).trans (g.slope t).1,
      (g.slope t).2.trans (by norm_num)⟩
  obtain ⟨δ,L,pδ,pL,hit⟩ := s.uniform_intersection vac ah ai per low ins launch rot la
  exact ⟨_,_,α,δ,L,ah,ai,g.degree,per,g.slope,
    fun t => (profile s.d s.rad s.pf s.eq s.ins).2 _ (ins t) (launch t),
    phase,rot,pδ,pL,hit⟩

end Persist.InteriorSeed
end PlasmaLean.Circular.Construction.Flow
