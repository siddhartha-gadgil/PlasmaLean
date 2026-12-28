/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarRays

/-! # A sharp launch term for the radial Kato inequality -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

structure Launch (u : Seed (charges e)) (L : ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ 1 (fun p => u.val (i,p))
  radial : ∀ i p q, ‖p‖ = ‖q‖ → u.val (i,p) = u.val (i,q)
  cap : ∀ i p, L < ‖p‖ → u.val (i,p) = 0

theorem plasma_launch {a : Preparation} {c N : ℝ} {z : Zone a c N}
    (k : (inventory z).Cover M P) (pl : P ≤ L) (e : ℝ) :
    Launch (plasmaSeed z e) L := by
  have c : Continuous (Pulse.Exterior.value (inventory z).profile 0) :=
    (inventory z).joint.comp (continuous_const.prodMk continuous_id)
  have j := (inventory z).cell_ae 0
  rw [(inventory z).origin e] at j
  have eq := Measure.eq_of_ae_eq ((seedCell_ae _).symm.trans j) (plasmaSeed z e).cont c
  constructor
  · intro i
    rw [eq]
    exact ((inventory z).smooth i).comp (contDiff_const.prodMk contDiff_id)
  · intro i x y h
    rw [eq]
    exact (inventory z).radial i 0 x y h
  intro i x h
  exact ((k.fits (inventory z) e) (i,x)).2 fun u => h.not_ge ((mem_closedBall_zero_iff.mp u).trans pl)

theorem vacuum_launch (e L : ℝ) : Launch (vacuumSeed (charges e)) L :=
  ⟨fun _ => contDiff_const,fun _ _ _ _ => rfl,fun _ _ _ => rfl⟩

def traceCost (l r₀ u : Seed (charges e)) (i : Fin 6) (Z h U : ℝ) (x : Change.Y) :=
  Kato.tensor (cropped (4*h) (test h)) (Kato.capped U (fun _ => 1)) 0 x *
    |Translate.seedProfile l r₀ Z i x - u.val (i,x.2)|

variable (r : Realization T e M P D Z L d par angle H l r₀) {u : Seed (charges e)}
    {α : ℝ} {Q : Fin 6 → ℝ × ℝ → Space → ℝ}

private theorem residual (w : Launch u L) (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (i : Fin 6) (R : ℝ) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ t ∈ Icc 0 T, ∀ x : Change.Y, ‖x.2‖ < R →
      let W := fun (_ : ℝ) (y : Change.Y) => u.val (i,y.2)
      |Change.slice (Q i) t x - Kato.dt W t x - acting W (speciesFlow r i) t x| ≤ J := by
  obtain ⟨N,pn,q⟩ := src.bound
  let G := fun y : ℝ × Space => u.val (i,y.2)
  have cg : ContDiff ℝ 1 G := (w.smooth i).comp contDiff_snd
  have k := isCompact_Icc (a:=(0:ℝ)) (b:=T) |>.prod (isCompact_closedBall (0:Space) R)
  obtain ⟨F,f⟩ := k.exists_bound_of_continuousOn (cg.continuous_fderiv one_ne_zero).continuousOn
  let B := max 1 (‖charges e i‖ * ((D+drivenEnvelope e M P D T par)+(D+drivenEnvelope e M P D T par)))
  have pb : 0 ≤ B := le_trans zero_le_one (le_max_left _ _)
  refine ⟨N+|F| * B,by positivity,?_⟩
  intro t ht x hx
  change |Change.slice (Q i) t x - Kato.dt (reference G) t x -
    acting (reference G) (speciesFlow r i) t x| ≤ _
  rw [sub_sub,acting,reference_action cg,← Real.norm_eq_abs]
  apply (norm_sub_le _ _).trans
  apply add_le_add (q i _ _)
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  have a : ‖speciesFlow r i t x‖ ≤ B :=
    velocity_bound e i (fun z => (signal_bound r t ht z).1) (fun z => (signal_bound r t ht z).2) x
  refine mul_le_mul ((f (t,x.2) ⟨ht,mem_closedBall_zero_iff.mpr hx.le⟩).trans
    (le_abs_self _)) ?_ (norm_nonneg _) (abs_nonneg _)
  rw [Prod.norm_def,norm_one]
  exact max_le (le_max_left _ _) ((norm_snd_le (speciesFlow r i t x)).trans a)

def normCost (u : Seed (charges e)) (i : Fin 6) (h : ℝ) (y : RayPoint) :=
  weight h (Front.velocity i y.2) y.1 *
    |phaseOf (speciesPhase r i) y - u.val (i,y.2)|

/-- Retain the exact initial integral in Kato's estimate, since its
cancellation will be needed to see a gain on a shrinking cone. -/
theorem radial_kato (w : Launch u L) (rate : ∀ s, 0 < s → angle i s = α/s^3)
    (pa : 0 ≤ α) (pu : 0 < U) (wide : 2*U < R) (reach : L < U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h : ℝ, 0 < h →
      Integrable (normCost r u i h) (Front.region T R) ∧
      (∫ y, normCost r u i h y ∂Front.region T R) ≤
        (∫ x, traceCost l r₀ u i Z h U x) + K*h^2 := by
  obtain ⟨Q,src⟩ := source_rep r.solution.bounds d
  obtain ⟨J,pj,cost⟩ := residual r w src i R
  refine ⟨J * (32 * (exp 1 * exp 1)) * volume.real (ball (0:Space) R),by positivity,?_⟩
  intro h ph
  have pb : 0 < 4*h := by positivity
  have ct := (smooth h).of_le (by simp : (1:ℕ∞ω) ≤ ∞)
  let W := fun (_ : ℝ) (y : Change.Y) => u.val (i,y.2)
  have cw : ContDiff ℝ 1 (Function.uncurry W) :=
    (w.smooth i).comp (contDiff_snd.comp contDiff_snd)
  let ρ := fun _ : Space => (1:ℝ)
  have cr : ContDiff ℝ 1 ρ := contDiff_const
  obtain ⟨S,k⟩ := cropped_probe (T:=T) pb pu ct cr (nonneg h) (fun _ => zero_le_one)
    (fun _ _ _ => rfl)
  have high : ∀ t ∈ Icc 0 T, ∀ x : Change.Y, U ≤ ‖x.2‖ → speciesPhase r i t x = W t x := by
    intro t _ x hx
    have j : x.2 ∉ closedBall (0:Space) L :=
      fun a => (reach.trans_le hx).not_ge (mem_closedBall_zero_iff.mp a)
    simp [speciesPhase,Change.slice,Change.density,indicator_of_notMem j,W,w.cap i _ (reach.trans_le hx)]
  have eq : normCost r u i h = Front.integrand i (Kato.field r i) (rawD r i W) (test h) ρ := by
    funext y
    simp [Front.integrand,rawD,normCost,weight,ρ,W,phaseOf,mul_comm]
  rw [eq]
  obtain ⟨int,a⟩ := test_left r i pb pu wide ct cr (off ph) k cw high
  refine ⟨int,?_⟩
  rw [a]
  apply (uncut r src i rate pa k cw (fun _ _ => w.radial i)).trans
  apply add_le_add le_rfl
  apply (test_right r src i pu wide.le ct cr (off ph) (nonneg h) (fun _ => zero_le_one)
    k cw cost).trans
  rw [show (∫ p in ball (0:Space) R, ρ p) = volume.real (ball (0:Space) R) by simp [ρ] ]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (integral_test ph T) pj)
    measureReal_nonneg).trans
  exact le_of_eq (by ring)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
