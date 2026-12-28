/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupCone

/-! # Velocity support of signed deviations and comparator derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Mild.Pulse Pulse.Retarded MaxwellGroup.Kirchhoff
open Average (V V_smooth)

namespace Stability

namespace Supremum


variable {x₀ : Total} {T ρ P M N R J δ l B : ℝ}
    {G : ℝ → Cell → Cell} {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {D H : Flight.Field} {a : Mild.Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {χ : Pulse.Weight} {Y : Pulse.Exterior.Profile} {V₀ : ℝ → Cell}
    {b : Space} {t : ℝ} {f g : ℝ → Total}

variable {A L I E K W U C : ℝ}

variable {F : Symbol} {c : Retarded.Profile} {κ : Space → ℝ}

variable {k : MaxwellGroup.Kernel} {p : 0 ≤ T}
    {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T}

open Rel.Kernel.Local.Reaction (allSlots)

variable {x : Total} {s S X : ℝ}


theorem Benchmark.zero (d : Benchmark G ρ A C L Y V₀) (ht : t ∈ Icc 0 A)
    (i : Fin 6) (p : Space) (o : p ∉ closedBall 0 L) : Y i (t,p) = 0 := by
  open Rel.Kernel.Local.Reaction in
    have e : ∀ᵐ v : Space, v ∉ closedBall 0 L → Y i (t,v) = 0 := by
      filter_upwards [species_ae (d.agrees t ht) i,species_ae (d.cap t ht) i] with v e c j
      exact e.symm.trans (c j)
    by_contra m
    let Z := {v : Space | v ∉ closedBall 0 L ∧ Y i (t,v) ≠ 0}
    have k : IsOpen Z := isClosed_closedBall.isOpen_compl.inter
      (isOpen_ne.preimage ((d.smooth i).continuous.comp
        ((continuous_const (y:=t)).prodMk continuous_id)))
    refine (k.measure_pos volume ⟨p,o,m⟩).ne' (measure_mono_null ?_ (ae_iff.mp e))
    exact fun _ h j => h.2 (j h.1)

theorem Window.off (v : Window b J Y χ) (d : Benchmark G ρ A C L Y V₀)
    (ht : t ∈ Icc 0 A) : Cutoff L (v.test.density t) := by
  obtain ⟨ψ,u⟩ := v.factor
  filter_upwards [v.test.density_ae t] with z k o
  rw [k,eval,u,d.zero ht _ _ o,mul_zero]

theorem Window.stream_off (v : Window b J Y χ) (d : Benchmark G ρ A C L Y V₀)
    (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (D H : Flight.Field)
    (ht : t ∈ Ioo 0 A) :
    Cutoff L ((Pulse.stream_test m q D H v.smooth v.compact pm).density t) := by
  obtain ⟨ψ,u⟩ := v.factor
  filter_upwards [(Pulse.stream_test m q D H v.smooth v.compact pm).density_ae t] with z k o
  have e : χ z.2.1 =ᶠ[𝓝 (t,z.1,z.2.2)] fun _ => 0 := by
    filter_upwards [continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds ht),
      continuous_snd.snd.continuousAt.eventually
        (isClosed_closedBall.isOpen_compl.mem_nhds o)] with y a b
    exact (u _ _ _ _).trans (by rw [d.zero (Ioo_subset_Icc_self a) _ _ b,mul_zero])
  simp [k,eval,Pulse.stream,e.fderiv_eq]

theorem Cutoff.sub {y : Total} (i : Cutoff L x) (j : Cutoff L y) : Cutoff L (x-y) := by
  filter_upwards [i,j,Lp.coeFn_sub x y] with z a b e o
  rw [e,Pi.sub_apply,a o,b o,sub_zero]

theorem Cutoff.generator (u : Cutoff L x) (h : ∀ i, Measurable (rate i)) (δ : ℝ) :
    Cutoff L ((multi h δ).generator 1 δ x) := by
  have k (i) := ((multi h δ).mp i).quasiMeasurePreserving.ae u
  filter_upwards [(multi h δ).generator_ae 1 δ x,ae_all_iff.mpr k,u] with z e j d o
  have a (i) : x ((multi h δ).phase i z) = 0 := by
    apply j i
    rw [mem_closedBall_zero_iff,multi_norm h δ i z,← mem_closedBall_zero_iff]
    exact o
  simp [e,a,d o]

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
