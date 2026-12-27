/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGlobalEnergySource
public import PlasmaLean.Design.CircularMovingGraphRelGlobalEnergyHistory

/-! # Energy accounting on the occupied phase cylinder -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime BoundedBox Channel)
open GraphMetric GraphMetric.LaunchCap CoilControl

open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction

open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Sample

/-- Actual cooling power on a time slice, integrated over all space. -/
def totalCooling (s : Sensors) (b : Calibrated) (P : Parameters) (L : ℝ)
    (g : Fin 6 → Spacetime → Space → ℝ) (t : ℝ) : ℝ :=
  ∫ x, localLoss s b P (Transport.stateAt L g t x)

/-- The energy of the six distributions includes rest energy. The Maxwell
energy is that of the evolved field with the prescribed static background
removed. -/
structure GlobalEnergy (s : Sensors) (b : Calibrated) (P : Parameters) (T L : ℝ)
    (g : Fin 6 → Spacetime → Space → ℝ) (x : Total) (V : MaxwellGroup.State)
    (J : ℝ → MaxwellGroup.State) : Prop where
  cooling : ∀ d ∈ Ico 0 T, IntervalIntegrable (totalCooling s b P L g) volume 0 d
  balance : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
    ‖forced V (fun t => -J t) t‖^2/2 + phaseMoment L g (energy masses) t +
      (∫ v in (0:ℝ)..t, totalCooling s b P L g v) = ‖V‖^2/2 + moment (energy masses) 0 x

namespace Sample

variable {L C : ℝ} {s : Sensors} {P : Parameters} {b : Calibrated}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}
    {g : Fin 6 → Spacetime → Space → ℝ}
    {q : Fin 6 → ℝ} {τ M N Q δ : ℕ → ℝ}
    {src : ∀ n, Source q (τ n) (P.loss + Sensors.shift P) (M n) (N n) (Q n)
      (combined P (s.theta b) (s.gain b P))}
    {rate : Fin 6 → ℝ → ℝ} {hr : ∀ i, Measurable (rate i)}
    {k : ℕ → MaxwellGroup.Kernel} {p : ∀ n, 0 ≤ τ n} {D : ℕ → Flight.Field}
    {x : ℕ → Total} {Y : ℕ → MaxwellGroup.State}
    {u : ∀ n, History (τ n)} {f : ℕ → ℝ → Total} {T R : ℝ} {h : ℕ → ℝ}
    {J : ℝ → MaxwellGroup.State}

theorem global_energy
    (w : Sample τ f T L C (fun _ => 0) s P F z g)
    (r : ∀ n, Pulse (src n) hr masses masses_pos (k n) (p n) (D n) (δ n) R (x n) (Y n) (u n) (f n))
    (i : Integrable J)
    (val : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ⇑(J t) =ᵐ[volume] sourceMoment masses q L g t)
    (cap : ∀ n, M n + τ n*N n ≤ s.v.M)
    (unit : ∀ n, (k n).UnitAt (h n)) (thin : Tendsto h atTop (𝓝 0))
    (init : ∀ n, x n = x 0 ∧ Y n = Y 0) :
    GlobalEnergy s b P T L g (x 0) (Y 0) J := by
  have loss {d : ℝ} := w.global_loss (d := d) (src := src) (p := p) (k := k) (D := D)
    (δ := δ) (x := x) (Y := Y) (u := u) (R₀ := R) r b
  have field {d : ℝ} := w.global_fields (d := d) (src := src) (p := p) (k := k) (D := D)
    (δ := δ) (x := x) (Y := Y) (u := u) (R₀ := R) r i val cap unit thin
    (show Tendsto Y atTop (𝓝 (Y 0)) from tendsto_const_nhds.congr'
      (.of_forall fun n => (init n).2.symm))
  have particle := w.global_moments (src := src) (p := p) (k := k) (D := D)
    (δ := δ) (x := x) (Y := Y) (u := u) (R := R) r
  refine ⟨fun d pd => (loss pd).1,?_⟩
  have nt : ∀ᵐ t ∂volume, t ≠ T := by simp [ae_iff]
  filter_upwards [particle,ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae nt] with t a ht ne
  have l : t ∈ Ico 0 T := ⟨ht.1.le,lt_of_le_of_ne ht.2 ne⟩
  have e := (field l).tendsto_at (show t ∈ Icc 0 t from ⟨ht.1.le,le_rfl⟩)
  have y := (((e.norm.pow 2).div_const 2).add (a (energy masses)
    (fun i => (smooth_energy masses masses_pos i).continuous))).add (loss l).2
  refine tendsto_nhds_unique y (tendsto_const_nhds.congr' ?_)
  filter_upwards [w.mono.tendsto_atTop.eventually (w.reach t l.2)] with n j
  have eq := (r (z n)).controlled_balance s b P
    (fun y a => (add_le_add_right (mul_le_mul_of_nonneg_right a.2
      (src (z n)).safe.growth) _).trans (cap (z n))) ⟨t,ht.1.le,j⟩
  rw [(init _).1,(init _).2] at eq
  simp only [MaxwellGroup.extend,projIcc_of_mem _ (show t ∈ Icc 0 (τ (z n)) from ⟨ht.1.le,j⟩)]
  exact eq.symm

end Sample
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
