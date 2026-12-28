/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupSigned

/-! # Ray decomposition for signed kinetic solutions -/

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


variable (r : Signed T m q pm D H f g)
include r

theorem Signed.point_balance (e : Smooth F) (cc : ∀ i, Continuous (c i)) (ck : ContDiff ℝ 1 κ)
    (t : ℝ) (w : Ray) {s : ℝ} (hs : s ∈ Icc 0 T) :
    Pulse.moment (light κ t w c F) s (f s) - Pulse.moment (light κ t w 0 (tangential m F)) s (f s) -
        Pulse.moment (stream m q D H (rayTest κ t w (Retarded.multiplier m F w))) s (f s)
      = Pulse.moment (Retarded.work m q D H κ t w c (Retarded.multiplier m F w)) s (f s) := by
  obtain ⟨C,cp,sup⟩ := r.support
  have off := (sup _ hs).mono fun _ j l => (j l).1
  have i := moment_int ((light_family e cc ck t).fixed w) cp off
  have j := moment_int ((light_family (c := 0) (tangential_smooth pm e)
    (fun _ => continuous_const) ck t).fixed w) cp off
  have v := moment_int (stream_continuous pm q D H
    (ray_smooth (a := Retarded.multiplier m F w) ck t w (normal_slot pm e w))) cp off
  unfold Pulse.moment
  erw [← integral_sub i j,← integral_sub (i.sub j) v]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Pi.sub_apply,eval,← mul_sub,decomposition pm q D H e c ck]

theorem Signed.balance (e : Smooth F) (cc : ∀ i, Continuous (c i)) (ck : ContDiff ℝ 1 κ)
    (ht : t ∈ Icc 0 T) (w : Ray) :
    let ψ := rayTest κ t w (Retarded.multiplier m F w)
    let W := Retarded.work m q D H κ t w c (Retarded.multiplier m F w)
    (∫ s in (0:ℝ)..t, Pulse.moment (light κ t w c F) s (f s)) -
      (∫ s in (0:ℝ)..t, Pulse.moment (light κ t w 0 (tangential m F)) s (f s)) =
      (∫ s in (0:ℝ)..t, Pulse.moment W s (f s) - Pulse.moment ψ s (g s)) -
        Pulse.moment ψ 0 (f 0) := by
  intro ψ W
  have cs : ∀ i, ContDiff ℝ 1 (ψ i) := ray_smooth ck t w (normal_slot pm e w)
  have i := along (r.moments (light_family e cc ck t)) ht w
  have j := along (r.moments (light_family (c := 0) (tangential_smooth pm e)
    (fun _ => continuous_const) ck t)) ht w
  obtain ⟨v,cv,hv,z⟩ := r.identity cs ht
  have l : Pulse.moment ψ t (f t) = 0 := by simp [ψ,Pulse.moment,eval,rayTest]
  rw [l,zero_sub] at z
  have sub : uIcc 0 t ⊆ Icc 0 T := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have y : (∫ s in (0:ℝ)..t, Pulse.moment W s (f s) - Pulse.moment ψ s (g s)) =
      ∫ s in (0:ℝ)..t, Pulse.moment (light κ t w c F) s (f s) -
        Pulse.moment (light κ t w 0 (tangential m F)) s (f s) - v s := by
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [hv s (sub hs)]
    have a := r.point_balance e cc ck t w (sub hs)
    unfold W ψ
    linarith only [a]
  erw [y,intervalIntegral.integral_sub (i.sub j) (cv.intervalIntegrable _ _),
    intervalIntegral.integral_sub i j,z]
  ring

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
