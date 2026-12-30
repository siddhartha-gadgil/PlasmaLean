/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltLapShiftTriangle
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltLapShiftMoment
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltLapShiftWeight

/-! # Joint continuity of differentiated ray moments on the time box -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt


open RelJump

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    (r : Pulse a h m pm k p D δ R x₀ u₀ u f)


variable {b : Kernel} {K : Space → ℝ} {t ξ s : ℝ}

namespace Triangle

def due (m : Fin 6 → ℝ) (b : Kernel) (K : Space → ℝ) (f : ℝ → Total)
    (t ξ : ℝ) (w : Ray) (s : ℝ) := moment (debit m b K t ξ w) s (f s)

include r

theorem due_split (a : Regular b) (c : ContDiff ℝ 1 K) (t ξ : ℝ) (w : Ray)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    due m b K f t ξ w s = moment (light K (t-ξ) w 0 (directed m b ξ)) s (f s) +
      moment (change m b K t ξ w) s (f s) := by
  obtain ⟨C,cp,sup⟩ := r.support
  have off := (sup _ hs).mono fun _ j l => (j l).1
  have i := moment_int ((light_family (c:=0) (directed_smooth pm a ξ) (fun _ =>
    continuous_const) c (t-ξ)).fixed w) cp off
  have j := moment_int ((change_family pm a c.continuous t ξ).fixed w) cp off
  unfold due moment
  erw [← integral_add i j]
  apply integral_congr_ae
  filter_upwards with z
  simp only [eval,debit,Pi.add_apply,mul_add]

theorem joint_moment {g : ℝ → Ray → Weight}
    (e : ∀ i, Continuous (fun x : (ℝ × Ray) × ℝ × Point => g x.1.1 x.1.2 i x.2))
    (ht : t ∈ Icc 0 T) :
    Joint (fun u w s => moment (g u w) s (f s)) t := by
  obtain ⟨C,cp,sup⟩ := r.support
  have off : ∀ s ∈ Icc 0 T, ∀ᵐ z ∂ν, (s,z.1,z.2.2) ∉ C → f s z = 0 :=
    fun s h => (sup _ h).mono fun _ j l => (j l).1
  let W := Icc 0 t ×ˢ (univ : Set Ray)
  have wc : IsCompact W := isCompact_Icc.prod isCompact_univ
  let φ := fun x : ℝ × Ray => g x.1 x.2
  have i := timed_moments (φ:=φ) (f:=f) wc e r.evolution.equation.cont cp off
  let σ := fun x : ℝ × Ray × ℝ => ((x.1,x.2.1),x.2.2)
  have j : MapsTo σ (Icc 0 t ×ˢ univ ×ˢ Icc 0 t) (W ×ˢ Icc 0 T) :=
    fun _ h => ⟨⟨h.1,h.2.1⟩,h.2.2.1,h.2.2.2.trans ht.2⟩
  have l : Continuous σ := (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
  exact i.comp l.continuousOn j


theorem due_joint (a : Regular b) (c : ContDiff ℝ 1 K) (ht : t ∈ Icc 0 T) :
    Joint (due m b K f t) t :=
  joint_moment r (g:=debit m b K t) (joint_debit pm a c t) ht

end Triangle

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
