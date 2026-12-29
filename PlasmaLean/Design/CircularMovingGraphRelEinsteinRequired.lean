/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinContinuity

/-! # Near-matching of the initial stock is necessary at high field -/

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
open scoped ContDiff ENNReal


namespace Device

open Bath.Burn.Rel.Einstein Grey

variable {tol : ℝ}

variable {τ b c ε : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

open Conduction

open Bath
variable {ρ M t χ : ℝ} {G : Space → ℝ}




/-- Candidate heat law with an arbitrary time history of the incident
brightness. The spectrum can change from point to point. -/
def FlatHistory {W : Set Space} {a : Preparation} {u : ℝ} (s : SI.System W)
    (x : Zone a u 1) (V : Set Space) (l h : ℝ) (q D X H : ℝ → Space → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), ∀ᵐ z ∂volume.restrict V,
    H t z ≤ 1 ∧ WithReturn s x D X H t z ∧ OneBand s l h (q t z) (D t z) t z

variable {V : Set Space} {l h : ℝ} {q D X H : ℝ → Space → ℝ}

theorem Record.launch_requirement (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (sub : V ⊆ axisTube ρ Λ)
    (n : 0 ≤ l) (u : l < h) (law : FlatHistory r.system x V l h q D X H) :
    ∀ᵐ z ∂volume.restrict V,
      ContinuousWithinAt (fun s => q s z) (Icc (0:ℝ) 10) 0 →
        response x.control 0 * G z * (modes l h*temperature x.control 0-q 0 z)
          ≤ modes l h*(1+x.control.C 0) := by
  apply Brightness.startup_inequality
  filter_upwards [law,ae_restrict_mem measurableSet_Ioo] with t ht k
  have j := Ioo_subset_Icc_self k
  filter_upwards [ht,ae_restrict_of_ae_restrict_of_subset sub
    (ae_restrict_mem env.cone.outer.op.measurableSet),
    ae_restrict_of_ae_restrict_of_subset sub (rec.brightness env j)] with z hz mem test
  obtain ⟨bound,good,S,T,spec,a,b⟩ := hz
  have w := necessary j good
  rw [b,test.heating (spec.flat n _ T)] at w
  rw [a,incident_stock u.le,env.agrees r rec.protected_core.undisturbed t j z mem,
    ← test.amplitude,← test.temperature_eq,brightnessPoint]
  have e := mul_div_cancel₀ (gyroReading r.system t z) test.positive.ne'
  have y := mul_le_mul_of_nonneg_left
    (w.trans (add_le_add_left bound _)) (modes_pos n u).le
  linarith only [y,congrArg (modes l h * ·) e]

private theorem enough {R : ℝ} (c : Rel.Control) {i q : ℝ} (p : 0 < i) (a : 20^2 ≤ R)
    (w : response c 0 * R * (i*temperature c 0-q) ≤ i*(1+c.C 0)) :
    16*i < q := by
  have h : (0:ℝ) ∈ Icc 0 10 := by norm_num
  by_contra! b
  have l : 0.4*i ≤ i*temperature c 0-q := by
    linarith only [b,mul_lt_mul_of_pos_left (launch_temperature c).1 p]
  have m : 160 ≤ response c 0 * R :=
    le_trans (by norm_num) (mul_le_mul (response_bounds c h).1 a (by norm_num) (response_pos c h).le)
  have j := mul_le_mul m l (by positivity) (by linarith only [m])
  linarith only [j,w,p,mul_lt_mul_of_pos_left (cooling_ceiling c h) p]

/-- The lower price applies to arbitrary right-continuous stocks
and almost-everywhere heat laws, not only to matched initial data. -/
theorem Record.launch_floor (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (sub : V ⊆ axisTube ρ Λ)
    (n : 0 ≤ l) (u : l < h) (law : FlatHistory r.system x V l h q D X H) :
    ∀ᵐ z ∂volume.restrict V,
      ContinuousWithinAt (fun s => q s z) (Icc (0:ℝ) 10) 0 →
        20^2 ≤ G z → 16*modes l h < q 0 z := by
  filter_upwards [rec.launch_requirement env sub n u law] with z hz b g
  exact enough x.control (modes_pos n u) g (hz b)


end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
