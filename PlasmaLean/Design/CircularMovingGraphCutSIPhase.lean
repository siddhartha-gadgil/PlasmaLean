/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutSIPopulation

/-! # Local phase measures imply the measured homogeneous observations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace Cuts

open Metric PhaseMoment Bath.Burn.Retain
open Bath.Burn Bath.Burn.Rel
namespace SI


open Bath.Burn.Rel.Kernel

variable {W : Set Space} {a : Preparation} {c N t : ℝ} {x : Space}

def phase (u : Capped W) (t : ℝ) (x : Space) :=
  (cap u.R).withDensity fun p => ENNReal.ofReal (u.f t x p)

theorem phase_test (u : Capped W) (t : ℝ) (x : Space)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : Space → G) :
    (∫ p, g p ∂phase u t x) = ∫ p, u.f t x p • g p ∂cap u.R := by
  have m : Measurable (u.f t x) :=
    u.density.comp ((measurable_const (a := (t,x))).prodMk measurable_id)
  rw [phase,integral_withDensity_eq_integral_toReal_smul m.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [u.bd t x] with p b
  rw [ENNReal.toReal_ofReal b.1.1]

theorem phase_number (u : Capped W) (t : ℝ) (x : Space) :
    u.number t x = (phase u t x).real univ := by
  have e := phase_test u t x (fun _ => (1:ℝ))
  simpa [Capped.number,Capped.moment,PhaseMoment.mean,part] using e.symm

namespace System
variable (s : System W)

theorem phase_flux (i : Fin 4) (t : ℝ) (x : Space) :
    s.flux i t x = ∫ p, speed i p ∂phase (s.u i) t x := by
  simp [phase_test,flux,PhaseMoment.mean,transport,s.velocity]

theorem phase_raw (i : Fin 4) (t : ℝ) (x : Space) :
    s.meter.raw i t x = Fusion.keV*∫ p, velWeight i p ∂phase (s.u i) t x := by
  rw [phase_test,← integral_const_mul]
  unfold meter Capped.raw Capped.moment PhaseMoment.mean
  apply integral_congr_ae
  filter_upwards with p
  rw [part,Capped.rawWeight,s.velocity,raw_si,v_eq,smul_eq_mul,velWeight]
  ring

def Fixed (z : Zone a c N) (h : t ∈ I) (x : Space) : Prop :=
  ∀ i, phase (s.u i) t x = ENNReal.ofReal (10^20*N) • population z h i

def Vacant (t : ℝ) (x : Space) : Prop := ∀ i, phase (s.u i) t x = 0

variable {s} {z : Zone a c N} {h : t ∈ I}

theorem Fixed.number (e : s.Fixed z h x) (i : PulseSpecies) :
    (s.u (position i)).number t x = 10^20*N * z.number i t := by
  rw [phase_number,e,measureReal_def,smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by have : 0 < N := lt_of_lt_of_le (by norm_num) z.density.1; positivity),
    ← measureReal_def,pop_number]

theorem Fixed.quiet (e : s.Fixed z h x) (i : Fin 4) : s.flux i t x = 0 := by
  rw [phase_flux,e,integral_smul_measure,pop_flux,smul_zero]

theorem Fixed.raw (e : s.Fixed z h x) (i : Fin 4) :
    s.meter.raw i t x = Fusion.keV*(10^20*N*vel z t i) := by
  rw [phase_raw,e,integral_smul_measure,pop_vel,smul_eq_mul,
    ENNReal.toReal_ofReal (by have : 0 < N := lt_of_lt_of_le (by norm_num) z.density.1; positivity)]

theorem Fixed.sum_raw (e : s.Fixed z h x) :
    (∑ i, s.meter.raw i t x) = 10^20*N * (Fusion.keV*z.measured t) := by
  simp_rw [e.raw]
  rw [← Finset.mul_sum,← Finset.mul_sum,vel_sum]
  ring

theorem Fixed.observed (e : s.Fixed z h x) (i : PulseSpecies) :
    let m := s.meter.profile t i
    m.n x = N*z.number i t ∧ m.j x = 0 ∧ m.e x = N*z.number i t*z.temperature i t := by
  dsimp only [Thermal.profile]
  refine ⟨?_,?_,?_⟩
  · change (s.u _).number t x / _ = _
    rw [e.number]
    ring
  · change _ • scale _ • s.flux _ t x = 0
    rw [e.quiet,smul_zero,smul_zero]
  rw [e.raw,mul_assoc N,← pop_temp z h i]
  unfold Fusion.keV
  ring

theorem Vacant.number (e : s.Vacant t x) (i : Fin 4) : (s.u i).number t x = 0 := by
  rw [phase_number,e i]
  simp

theorem Vacant.quiet (e : s.Vacant t x) (i : Fin 4) : s.flux i t x = 0 := by
  rw [phase_flux,e i,integral_zero_measure]

theorem Vacant.raw (e : s.Vacant t x) (i : Fin 4) : s.meter.raw i t x = 0 := by
  rw [phase_raw,e i,integral_zero_measure,mul_zero]

theorem Vacant.sum_raw (e : s.Vacant t x) : (∑ i, s.meter.raw i t x) = 0 :=
  Finset.sum_eq_zero fun i _ => e.raw i

end System

end SI
end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
