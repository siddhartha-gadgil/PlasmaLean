/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinStartup

/-! # A local obstruction to a small photon preload on a wide band -/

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




/-- At a spacetime point, the measured material fields, the radiation
energy and the returned power all refer to one and the same band.
The single-particle spectra may be chosen separately at each point. -/
def OneBand {W : Set Space} (u : SI.System W) (l h q D t : ℝ) (z : Space) : Prop :=
  ∃ S T, Band l h S ∧ q = stock (incident l h T) ∧
    D = returnPower (spectrum (u.B t z) S) (incident l h T) (SI.phase (u.u 2) t z)

/-- All paths, including arbitrary incoming radiation, fail if the
local stock is right-continuous, initially at most 0.1, the occupation
is flat on a wide band and additional heating is capped at one.
The conclusion is restricted to the stated approximation. -/
def Excluded {W : Set Space} {a : Preparation} {u : ℝ} (s : SI.System W)
    (x : Zone a u 1) (V : Set Space) (l h : ℝ) : Prop :=
  ∀ q D X H : ℝ → Space → ℝ, (∀ᵐ z ∂volume.restrict V,
    q 0 z ≤ 0.1 ∧ ContinuousWithinAt (fun t => q t z) (Icc (0:ℝ) 10) 0) →
    ¬ ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), ∀ᵐ z ∂volume.restrict V,
      H t z ≤ 1 ∧ WithReturn s x D X H t z ∧ OneBand s l h (q t z) (D t z) t z

theorem Record.wide (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) {l h : ℝ}
    (n : 0 ≤ l) (u : l < h) (wide : 0.014 ≤ modes l h)
    {V : Set Space} (sub : V ⊆ axisTube ρ Λ) (pos : 0 < volume V)
    (strong : ∀ᵐ z ∂volume.restrict V, 20^2 ≤ G z) :
    Excluded r.system x V l h := by
  intro q D X H small eq
  apply Brightness.no_small_start pos q small
  filter_upwards [eq,ae_restrict_mem measurableSet_Ioo] with t law ht
  have j := Ioo_subset_Icc_self ht
  filter_upwards [law,strong,ae_restrict_of_ae_restrict_of_subset sub
    (ae_restrict_mem env.cone.outer.op.measurableSet),
    ae_restrict_of_ae_restrict_of_subset sub (rec.brightness env j)] with z hz high mem test
  obtain ⟨bound,good,S,T,spec,a,b⟩ := hz
  rw [env.agrees r rec.protected_core.undisturbed t j z mem] at high
  rw [a]
  exact test.stock_floor j high good bound n u wide spec b

theorem Record.large_fundamental (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (he : 0 < ε)
    (target : 4000 < magneticUnit ε * (d.l/2)) :
    Excluded r.system x (axisTube (ρ/2) Λ)
      (lowEdge (bottom d ε ρ)) (highEdge (Conduction.peak d ε ρ)) := by
  have a : 0 < bottom d ε ρ := lt_of_lt_of_le (by norm_num) env.bounds.1
  have b := env.bounds.2.1
  have e := edges a b
  have high (z : Space) (hz : z ∈ axisTube ρ Λ) : 4000^2 ≤ G z := by
    have v := env.cone.outer.high r he target rec.protected_core.undisturbed 0 (by norm_num) z hz
    rw [env.agrees r rec.protected_core.undisturbed 0 (by norm_num) z hz]
    exact pow_le_pow_left₀ (by norm_num) v.le _
  have j := axis_mem env.cone.outer.radius env.cone.outer.scale
  have y := (high _ j).trans (env.extrema j).2
  have sub : axisTube (ρ/2) Λ ⊆ axisTube ρ Λ := preimage_mono
    (thickening_mono (half_le_self env.cone.outer.radius.le) _)
  apply rec.wide env e.1.le e.2 (many a b y) sub env.cone.inner.positive
  filter_upwards [ae_restrict_mem env.cone.inner.op.measurableSet] with z hz
  exact le_trans (by norm_num) (high z (sub hz))

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
