/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnRaysCurrent
public import PlasmaLean.Design.CircularMovingGraphRelColumnElectricTestLimit
public import PlasmaLean.Design.CircularMovingGraphRelColumnDeviationStrip
public import PlasmaLean.Design.CircularMovingGraphRelExteriorWeighted

/-! # Comparison with a radial cell on a cone free of incident waves -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

open Kernel.Local.Reaction Planar
open Average (Spacetime)


variable {T e M P D Z L A : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {V : ℝ → Cell} {χ : Pulse.Exterior.Profile} {ψ : ℝ × Space → ℝ}

open Pulse.Exterior

/-- A homogeneous source solution on the interval of interest.
Its smooth extension is used only to build compact tests. -/
structure RadialPath (T ρ : ℝ) (G : ℝ → Cell → Cell) (V : ℝ → Cell)
    (χ : Pulse.Exterior.Profile) : Prop where
  cont : Continuous V
  smooth : ∀ i, ContDiff ℝ 1 (χ i)
  compact : ∀ i, HasCompactSupport (χ i)
  radial : Radial χ
  values : ∀ t ∈ Icc 0 T, ⇑(V t) =ᵐ[Species.μ] value χ t
  ode : ∀ t ∈ Ioo 0 T, ∀ᵐ y ∂Species.μ,
    dt χ t y = G t (V t) y - ρ * V t y

namespace Realization

abbrev Reference (V : ℝ → Cell) (χ : Pulse.Exterior.Profile) :=
  RadialPath T (par.loss + Transfer.Sensors.shift par)
    (Mild.combined par (r.s.theta d) (r.s.gain d par)) V χ

def slope (U : ℝ) :=
  (r.src.K:ℝ) + (par.loss + Transfer.Sensors.shift par) + (1+U*(10*(T*‖charges e‖)))

def electricMass (ψ : ℝ × Space → ℝ) (x : ℝ × Space) :=
  ‖(r.Y (projectLine x)).1‖ * ψ x

theorem measured (v : r.Reference V χ) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ {A : ℝ}, A ∈ Ioo 0 T → ∀ {ψ : ℝ × Space → ℝ},
      ContDiff ℝ 1 ψ → HasCompactSupport ψ → (∀ x, 0 ≤ ψ x) →
      (∀ t ∈ Ioo 0 A, ∀ x u, ‖u‖ ≤ 1 → fderiv ℝ ψ (t,x) (1,u) ≤ -r.slope U * ψ (t,x)) →
      (∀ t x, x ∉ ball (0:Space) r.b → ψ (t,x) = 0) →
      (∀ t ∈ Ioc 0 A, ∀ x : Space, ψ (t,x) ≠ 0 → Line.electric H 0 (t,x 2) = 0) →
      (∀ᵐ x, ψ (0,x) ≠ 0 → atPoint r.x₀ x = V 0) →
      Weighs A (deviationMass ψ (density L r.g) V)
        (U * (∫ x, r.electricMass ψ x ∂strip A) / (1+U*(10*(T*‖charges e‖)))) := by
  obtain ⟨U,b,m⟩ := Pulse.Exterior.weighted (charges e) v.smooth v.compact v.radial
  refine ⟨U,b,?_⟩
  intro A ha ψ c k nn dψ off free init
  have j := deviation r.sample ha r.mono v.cont c.continuous nn off
  have lim := r.electric_test ha c.continuous k off free
  refine ⟨j.1,j.2 ((lim.const_mul U).div_const _) ?_⟩
  have t := r.pt
  have pos : 0 < 1+U*(10*(T*‖charges e‖)) := by positivity
  have l : r.slope U - (r.src.K + (par.loss + Transfer.Sensors.shift par)) =
      1+U*(10*(T*‖charges e‖)) := by rw [slope,add_sub_cancel_left]
  filter_upwards [r.full] with n hn
  let i := (r.z ∘ r.φ) n
  let E₀ := E (r.k i) r.pt.le (r.u i)
  let U₀ := B (r.k i) r.pt.le noField (r.u i)
  have eq := (r.run i).equation
  have at₀ : r.f i 0 = r.x₀ :=
    eq.initial (Species.streaming masses (charges e) masses_pos E₀ U₀) r.pt.le
  have a₀ : wdist ψ (r.f i) V 0 = 0 := wdist_zero (by rw [at₀]; exact init)
  have a (y) (hy : y ∈ Icc 0 A) : ∀ᵐ z ∂Species.ν, L < ‖z.2.2‖ → r.f i y z = 0 := by
    have h : y ∈ Icc 0 (r.t i) := Icc_subset_Icc_right (ha.2.le.trans_eq hn.1.symm) hy
    filter_upwards [r.sample.cap i y h] with z hz u
    exact hz (by simpa using u)
  have q := (m (a := r.src) (D := E₀) (H := U₀) (pm := masses_pos) (h := r.measurable)
    (δ := r.δ i) eq ha.1.le ha.2.le (r.pd i) a
    (fun _ y => v.values _ (Icc_subset_Icc_right ha.2.le y))
    (fun _ y => v.ode _ ⟨y.1,y.2.trans ha.2⟩) c k nn dψ).2
  rw [a₀,zero_add,l] at q
  apply (le_div_iff₀' pos).mpr
  exact le_trans (le_add_of_nonneg_left (wdist_nonneg ψ (r.f i) V nn A)) q

end Realization

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
