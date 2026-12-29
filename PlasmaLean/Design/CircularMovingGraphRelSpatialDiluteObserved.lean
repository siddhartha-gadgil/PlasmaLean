/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteJoint
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxSurvey

/-! # One observation with signed current scans and a paid radiation band -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute


open Relaxation Relaxation.Aperture Conduction

variable {τ b c a ρ Bmax : ℝ} (d : Device τ b)

/-- The observer, reaction, launch, time history and reading are all
witnessed on a single trajectory. -/
def Observed (a ρ Bmax H h ξ : ℝ) (x : Zone d.a c 1) (y : Zone d.a c 0.9)
    (criterion : ℝ → Set Space → (ℝ → Set Space) → Prop) (α : Fin 6 → ℝ)
    (draw : ℝ≥0) (minD e b' z f : ℝ) : Prop :=
  ∃ (P : Parameters) (P₀ R N Q L C Λ : ℝ) (s : Sensors) (B : Set Space) (lo hi E₀ B₀ Z F : ℝ),
    P.c = c ∧ P.q = 0.01 ∧ Q < L ∧ minD < SI.light*Λ ∧
    E₀ / (SI.light*Λ) < e ∧ B₀ / (SI.light*Λ) < b' ∧
    Z / (SI.light*Λ) < z ∧ F / (SI.light*Λ) < f ∧
    ∃ p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ, criterion Λ p.E p.U ∧
    ∃ o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 (Gyro.epsVac/a^2)
      (MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ),
    ∃ r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ, d.Record p o draw E₀ B₀ Z F r ∧
      Scan r H h ξ ∧ Joint a ρ Bmax p r (o.history r)

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {criterion : ℝ → Set Space → (ℝ → Set Space) → Prop}

open CollarEnergy

theorem observe (op : d.Operating x y (Gyro.epsVac/a^2) criterion) (scale : 1 ≤ a)
    (limit : Real.sqrt (Conduction.peak d Gyro.epsVac ρ) / a < Bmax)
    (pulse : ∀ᶠ Λ : ℝ in atTop, d.DiluteScenarios a ρ Λ) :
    ∃ H : ℝ, 0 < H ∧ ∀ h ∈ Ioc (0:ℝ) H,
    ∀ ξ : ℝ, 0 < ξ → ∃ A : Fin 6 → ℝ, (∀ i, 0 < A i) ∧
    ∀ α : Fin 6 → ℝ, (∀ i, A i ≤ α i) →
    ∀ draw : ℝ≥0, ∀ minD e m z f : ℝ, 0 < e → 0 < m → 0 < z → 0 < f →
      Observed d a ρ Bmax H h ξ x y criterion α draw minD e m z f := by
  obtain ⟨B,_,_,lo,hi,_,_,P,P₀,R,N,Q,_,hc,hq,pa,_,_,pn,_,tr⟩ := op
  have he := div_pos Gyro.eps_pos (sq_pos_of_pos (zero_lt_one.trans_le scale))
  have j : Trials d x y (Gyro.epsVac/a^2) P P₀ R N Q B lo hi criterion := tr
  obtain ⟨H,pH,l⟩ := scans d x y P P₀ R N Q j.reference he (by positivity)
  refine ⟨H,pH,?_⟩
  intro h hh ξ pξ
  obtain ⟨A,pA,scan⟩ := l h hh ξ pξ
  refine ⟨A,pA,?_⟩
  intro α af draw minD e b' z f pe pb pz pf
  have ha : ∀ i, 0 ≤ α i := fun i => (pA i).le.trans (af i)
  obtain ⟨u,w⟩ := tr
  obtain ⟨L,ql,C,E₀,B₀,Z,F,_,_,_,_,test⟩ := (w α ha).exists
  let S := max L (Rel.Collision.A+7000)
  have sf : Rel.Collision.A+7000 ≤ S := le_max_right _ _
  have scales : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  have small (a : ℝ) {δ : ℝ} (p : 0 < δ) :
      ∀ᶠ Λ : ℝ in atTop, a / (SI.light*Λ) < δ :=
    ((tendsto_const_nhds (x:=a)).div_atTop scales).eventually (gt_mem_nhds p)
  obtain ⟨Λ,⟨ok,ready⟩,_,gt,xs,b,z,f,h⟩ := ((pulse.and (scan L)).and
    ((eventually_ge_atTop 1).and ((scales.eventually (eventually_gt_atTop minD)).and
    ((small E₀ pe).and ((small B₀ pb).and ((small Z pz).and
      ((small F pf).and (test S (le_max_left _ _) sf)))))))).exists
  obtain ⟨_,_,_,⟨r⟩,_,p,good,k⟩ := h
  obtain ⟨o,rec⟩ := k draw
  obtain ⟨r',_,_,q⟩ := rec r
  exact ⟨P,P₀,R,N,Q,L,C,Λ,Sensors.radial _ u S sf,B,lo,hi,E₀,B₀,Z,F,hc,hq,ql,gt,xs,b,z,f,
    p,good,o,r',q,ready af r',joint q scale ok limit⟩


end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
