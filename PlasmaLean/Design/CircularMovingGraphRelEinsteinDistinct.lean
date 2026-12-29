/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinQuadratic

/-! # The two opacity prescriptions differ on a time interval -/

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

variable (c : Rel.Control) {F : Space → ℝ} {χ N τ : ℝ}

/-- Every positive prefix contains a nonempty open time set of
disagreement between the fixed-mode and the fixed-χ predictions.
The time set is independent of the field strength. -/
theorem distinct_window (h : τ ∈ Ioc 0 10) (p : 0 < χ) (N : ℝ) :
    ∃ J : Set ℝ, IsOpen J ∧ 0 < volume J ∧ J ⊆ Ioo 0 τ ∧
      ∀ t ∈ J, N * Gyro.gross c t ≠ χ * c.k t * response c t := by
  let f := fun t => N * Gyro.gross c t - χ * c.k t * response c t
  have u : ContinuousOn c.k (Icc 0 10) :=
    fun _ ht => (c.dk ht).continuousAt.continuousWithinAt
  have v : ContinuousOn f (Icc 0 10) :=
    (continuousOn_const.mul (Gyro.continuous_gross c)).sub
      ((continuousOn_const.mul u).mul (response_continuous c))
  let J := Ioo 0 τ ∩ f ⁻¹' ({0}ᶜ)
  have sub : Ioo 0 τ ⊆ Icc 0 10 := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right h.2)
  have o : IsOpen J := (v.mono sub).isOpen_inter_preimage isOpen_Ioo isClosed_singleton.isOpen_compl
  obtain ⟨t,ht,b⟩ := mismatch c h p N
  have a : f t ∈ ({0}ᶜ : Set ℝ) := sub_ne_zero.mpr b
  have z : t ∈ closure (Ioo (0:ℝ) τ) := by rw [closure_Ioo h.1.ne]; exact ht
  have : NeBot (𝓝[Ioo (0:ℝ) τ] t) := mem_closure_iff_nhdsWithin_neBot.mp z
  have m := (v t (Icc_subset_Icc_right h.2 ht)).mono sub
  have e : ∀ᶠ s in 𝓝[Ioo (0:ℝ) τ] t, f s ∈ ({0}ᶜ : Set ℝ) :=
    m.eventually (isClosed_singleton.isOpen_compl.mem_nhds a)
  exact ⟨J,o,o.measure_pos volume (eventually_mem_nhdsWithin.and e).exists,inter_subset_left,
    fun _ y => sub_ne_zero.mp y.2⟩

/-- The contradiction persists under arbitrary positive mode counts
and at all positions of any shared high-field envelope. -/
theorem opacity_mismatch (h : τ ∈ Ioc 0 10) (p : 0 < χ) (q : 0 < N)
    (f : Continuous F) (a : ∀ z, 4 ≤ F z) :
    ∃ J : Set ℝ, IsOpen J ∧ 0 < volume J ∧ J ⊆ Ioo 0 τ ∧
      ∀ t ∈ J, ∀ z, (Grey.medium c p f).rate t z ≠ (transfer c N f).rate t z := by
  obtain ⟨J,o,b,m,k⟩ := distinct_window c h p N
  refine ⟨J,o,b,m,?_⟩
  intro t ht z e
  have u : t ∈ Icc (0:ℝ) 10 := Icc_subset_Icc_right h.2 (Ioo_subset_Icc_self (m ht))
  have r : 0 < c.k t := lt_trans (by norm_num) (Grey.kinetic c u).1
  have g : 0 < F z := lt_of_lt_of_le (by norm_num) (a z)
  rw [Grey.rate c p f u,rate c f N u,div_eq_div_iff (mul_pos p r).ne' q.ne'] at e
  exact k _ ht (mul_right_cancel₀ g.ne' (by linarith only [e]))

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




/-- At every time in the open window, the adjustable-opacity
coefficient differs almost everywhere on the tube from the response
per photon energy of the *same* recorded run. -/
theorem Record.distinct_opacity (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) {l h T : ℝ}
    (ht : T ∈ Ioc 0 10) (pχ : 0 < χ) (n : 0 ≤ l) (u : l < h) :
    ∃ J : Set ℝ, IsOpen J ∧ 0 < volume J ∧ J ⊆ Ioo 0 T ∧
      ∀ t ∈ J, ∀ᵐ z ∂volume.restrict (axisTube ρ Λ),
        (Grey.medium x.control pχ env.continuous).rate t z ≠
          opacity (brightnessReading r.system t z) l h := by
  obtain ⟨J,o,b,m,k⟩ := Brightness.opacity_mismatch x.control ht pχ
    (modes_pos n u) env.continuous env.lower
  refine ⟨J,o,b,m,?_⟩
  intro t j
  have e : t ∈ Icc (0:ℝ) 10 := Icc_subset_Icc_right ht.2 (Ioo_subset_Icc_self (m j))
  filter_upwards [rec.band_read env (modes l h) e] with z xz
  rw [opacity,← xz.2.2]
  exact k _ j z

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
