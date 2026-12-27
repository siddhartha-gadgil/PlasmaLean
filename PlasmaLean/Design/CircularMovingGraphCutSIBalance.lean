/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutSI

/-! # Species balances from SI kinetic tests -/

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


def charge (i : Fin 4) := (1.602176634e-19:ℝ)*(![(1:ℝ),1,-1,2] i)

/-- These are the microscopic thermal equations. Momentum is in keV/c,
position in metres and time in seconds. Only the force, velocity and
angular law are specified here. Spatial moment estimates follow below. -/
structure System (W : Set Space) where
  u : Fin 4 → Capped W
  E : ℝ → Space → Space
  B : ℝ → Space → Space
  ν : Fin 4 → ℝ → ℝ
  velocity : ∀ i, (u i).V = speed i
  acceleration : ∀ i t x p, (u i).A t x p = force (charge i) i (E t x) (B t x) p
  scattering : ∀ i h p, (u i).Ω h p = ν i ‖p‖ * Bath.AngleTest.lap h p

namespace System
variable {W : Set Space} (s : System W)

/-- Number flux and signed particle source, without any thermal weighting. -/
def flux (i : Fin 4) := mean (s.u i).R (transport (s.u i).f (s.u i).V (fun _ => 1))
def source (i : Fin 4) := mean (s.u i).R (s.u i).S
def born (i : Fin 4) := mean (s.u i).R (part (s.u i).S (kinetic i))
def energyFlux (i : Fin 4) := mean (s.u i).R (transport (s.u i).f (s.u i).V (kinetic i))
def work (i : Fin 4) (t : ℝ) (x : Space) := charge i*⟪s.E t x,s.flux i t x⟫

theorem particles (i : Fin 4) :
    ∃ M, Balance W 10 M (s.u i).number (s.source i) (s.flux i) := by
  have eq : forcing (s.u i).f (s.u i).S (s.u i).A (s.u i).Ω (fun _ => 1) =
      (s.u i).S := by
    funext t x p
    simp [forcing,s.scattering,lap_zero (h := fun _ => 1) (fun _ _ _ => rfl)]
  have b := (s.u i).balance (h := fun _ => 1) contDiff_const
  rw [eq] at b
  exact b

theorem gains (i : Fin 4) : Major (s.u i).R (part (s.u i).S (kinetic i)) := by
  have m := (smooth i).continuous
  obtain ⟨K,p,b⟩ := (s.u i).bounded m
  refine ⟨(m.measurable.comp measurable_snd).mul (s.u i).source,
    fun _ => K*(s.u i).M,integrable_const _,fun t x => ?_⟩
  filter_upwards [b,(s.u i).bd t x] with v hv h
  rw [part,norm_mul]
  exact mul_le_mul hv h.2.1 (norm_nonneg _) p

theorem tested_energy (i : Fin 4) :
    mean (s.u i).R (forcing (s.u i).f (s.u i).S (s.u i).A (s.u i).Ω (kinetic i)) =
    s.born i + s.work i := by
  let a := s.u i
  funext t x
  let L := charge i • (innerSL ℝ (s.E t x))
  let g := transport a.f a.V (fun _ => 1) t x
  have j : Integrable g (cap a.R) := (a.flows (h := fun _ => 1) contDiff_const).slice t x
  change _ = (∫ p, part a.S (kinetic i) t x p ∂cap a.R) + L (∫ p, g p ∂cap a.R)
  rw [← L.integral_comp_comm j,← integral_add ((s.gains i).slice t x) (L.integrable_comp j)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have applyL (v : Space) : L v = charge i*⟪s.E t x,v⟫ := rfl
  simp only [forcing,s.scattering,s.acceleration,lap_kinetic,electric,part,g,transport,a,
    s.velocity,applyL,real_inner_smul_right]
  ring

theorem energy (i : Fin 4) :
    ∃ M, Balance W 10 M ((s.u i).moment (kinetic i)) (s.born i+s.work i) (s.energyFlux i) := by
  rw [← s.tested_energy]
  exact (s.u i).balance (smooth i)

/-- Net thermal particle current, in amperes per square metre. -/
def current (t : ℝ) (x : Space) := ∑ i, charge i • s.flux i t x

theorem total_work (t : ℝ) (x : Space) :
    (∑ i, s.work i) t x = ⟪s.E t x,s.current t x⟫ := by
  simp only [Finset.sum_apply,work,current,inner_sum,real_inner_smul_right]

def lab := ∑ i, (s.u i).moment (kinetic i)
def meter : Thermal where
  ρ := fun i => (s.u i).number
  raw := fun i => (s.u i).raw (mass i)
  j := fun i => (s.u i).current (scale i)

def rate := ∑ i, s.energyFlux i

/-- Addition keeps the signed work and all four energy fluxes. -/
theorem total (mw : MeasurableSet W) :
    ∃ M, Balance W 10 M s.lab ((∑ i, s.born i)+(∑ i, s.work i)) s.rate := by
  rw [← Finset.sum_add_distrib]
  exact Balance.four mw s.energy

end System

/-- Reaction powers in watts per cubic metre. The first field counts
events at the stipulated 17589 keV. The sink includes incident fuel
kinetic energy and controlled cooling. -/
structure Powers where
  release : ℝ → Space → ℝ
  alpha : ℝ → Space → ℝ
  rad : ℝ → Space → ℝ
  sink : ℝ → Space → ℝ

namespace System
variable {W : Set Space} (s : System W) (p : Powers)

def signals : Signals where
  fusion := p.release
  alpha := p.alpha
  radiation := p.rad
  sink := p.sink
  work := ∑ i, s.work i
  lab := s.lab
  flux := s.rate
  count := fun i => (s.u (position i)).number
  current := fun i => s.flux (position i)

/-- Source moments in each phase cell, before any spatial integration. -/
structure Moments : Prop where
  particles : ∀ i, s.source (position i) = fun t x => -i.burned (p.release t x)
  energy : (∑ i, s.born i) = p.alpha-p.rad-p.sink

theorem balances (mw : MeasurableSet W) (m : s.Moments p) :
    let d := s.signals p
    ∃ M, Balance W 10 M d.lab d.heating d.flux ∧
      ∀ i, Balance W 10 M (d.count i) (d.consumption i) (d.current i) := by
  let d := s.signals p
  obtain ⟨M,h⟩ := s.total mw
  rw [m.energy] at h
  have e : Balance W 10 M d.lab d.heating d.flux := h
  have part (i : PulseSpecies) :
      ∃ N, Balance W 10 N (d.count i) (d.consumption i) (d.current i) := by
    obtain ⟨N,j⟩ := s.particles (position i)
    rw [m.particles i] at j
    exact ⟨N,j⟩
  choose n v using part
  refine ⟨max M (max (n .deuterium) (max (n .tritium) (n .electron))),
    e.grow (le_max_left _ _),fun i => (v i).grow (le_max_of_le_right ?_)⟩
  cases i <;> simp

end System

end SI
end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
