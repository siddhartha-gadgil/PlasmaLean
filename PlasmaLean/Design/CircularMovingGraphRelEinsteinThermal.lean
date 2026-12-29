/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinLocal

/-! # Mean brightness, Einstein heating and residual cooling -/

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


namespace Brightness

open Bath.Burn.Rel.Einstein Grey

variable (c : Rel.Control) {F : Space → ℝ} {N M t : ℝ}
    (cf : Continuous F) (p : 0 < N) (lo : ∀ z, 4 ≤ F z) (hi : ∀ z, F z ≤ M)

open Bath

theorem mean_positive {m : Medium} {S : ℝ → ℝ} {r u : ℝ}
    (g : Regime m S r u) (h : t ∈ Icc (0:ℝ) 10) (z : Space) :
    0 < m.mean (S 0) t z := by
  apply (integral_pos_iff_support_of_nonneg
    (fun n => (g.intensity_bound h z (Grey.velocity n)).1.le) (g.integrable h z)).mpr
  have j : Function.support (fun n => m.intensity (S 0) t z (Grey.velocity n)) = univ :=
    eq_univ_of_forall fun _ => (g.intensity_bound h z _).1.ne'
  rw [j,measure_univ]
  exact zero_lt_one

/-- The angular mean is converted to a brightness temperature for
the grey approximation. The same band is used along every ray. -/
def incidentField (m : Medium) (q L H t : ℝ) (z : Space) :=
  incident L H (m.mean q t z / modes L H)

theorem stock_agrees {L H : ℝ} (n : 0 ≤ L) (r : L < H) (m : Medium) (q t : ℝ)
    (z : Space) : stock (incidentField m q L H t z) = m.mean q t z := by
  rw [incidentField,incident_stock r.le,mul_div_cancel₀ _ (modes_pos n r).ne']

variable {a : Preparation} {u J : ℝ} (x : Zone a u J)

include p lo hi in
theorem budget (cost : 6.02*M*N ≤ 0.1) (z : Space) :
    let m := transfer x.control N cf
    let L := fun t => m.loss (source x.control N 0) t z
    Gyro.Split x L ∧ ∀ t ∈ Icc (0:ℝ) 10,
      0.8 < x.control.B t + L t ∧ 8.71 < x.control.C t - L t := by
  intro m L
  have l (t : ℝ) (h : t ∈ Icc 0 10) : |L t| ≤ 0.1 :=
    (debit x.control cf p lo hi h z).trans cost
  refine ⟨Gyro.rebook x ((controlled x.control cf p lo).loss_cont z) ?_,?_⟩
  · intro t h
    linarith only [(abs_le.mp (l t h)).2,Gyro.cooling_floor x.control h]
  intro t h
  exact ⟨by linarith only [(abs_le.mp (l t h)).1,free_free x.control h],
    by linarith only [(abs_le.mp (l t h)).2,Gyro.cooling_floor x.control h]⟩

end Brightness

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



variable {l h : ℝ}

/-- For each band-supported spectrum of the prescribed total power,
the heating assigned to the plasma agrees with the spectral heating
functional at the reconstructed mean brightness. -/
theorem Record.band_heat (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (n : 0 ≤ l) (u : l < h) (ht : t ∈ Icc (0:ℝ) 10) :
    let m := Brightness.transfer x.control (modes l h) env.continuous
    let q := Brightness.source x.control (modes l h) 0
    ∀ᵐ z ∂volume.restrict (axisTube ρ Λ),
      ∀ {S : ℝ → Measure ℝ}, Band l h S →
        returnPower (spectrum (r.system.B t z) S) (Brightness.incidentField m q l h t z)
          (SI.phase (r.system.u 2) t z) = m.returned q t z := by
  intro m q
  filter_upwards [rec.band_read env (modes l h) ht] with z b S a
  rw [Brightness.incidentField,b.1.identified n u a,incident_stock u.le,
    mul_div_cancel₀ _ (modes_pos n u).ne',Medium.returned,b.2.2]
  rfl

theorem Record.band_balance (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G)
    {i : ℝ} (p : 0 < i) (cost : 6.02*M*i ≤ 0.1) (ht : t ∈ Icc (0:ℝ) 10) :
    let m := Brightness.transfer x.control i env.continuous
    let q := Brightness.source x.control i 0
    ∀ᵐ z ∂volume.restrict (axisTube ρ Λ),
      WithReturn r.system x (m.returned q) (fun s z => x.control.C s - m.loss q s z)
        (fun _ _ => 0) t z := by
  intro m q
  filter_upwards [rec.band_read env i ht] with z observed
  have room : 8.71 < x.control.C t - m.loss q t z :=
    ((Brightness.budget env.continuous p env.lower env.upper x cost z).2 t ht).2
  refine ⟨by dsimp only; linarith only [room],?_⟩
  unfold Gyro.Balance
  convert x.book.thermal t ht using 1
  · rfl
  dsimp only
  have read : gyroReading r.system t z = m.emission t z := observed.2.1
  rw [read,Medium.returned,Medium.loss]
  ring

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
