/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRetardedRay

/-! # Normal and tangential parts of the spherical Maxwell tests -/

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

variable {m q : Fin 6 → ℝ} {b : Symbol} {K : Space → ℝ}

abbrev Profile := Fin 6 → Space → ℝ

def electric (m q : Fin 6 → ℝ) (e : Space) : Symbol :=
  fun i w p => q i • (e + ⟪V (m i) p,e⟫ • w)

def charge (m q : Fin 6 → ℝ) (e : Space) : Profile :=
  fun i p => -(q i * ⟪V (m i) p,e⟫)

def magnetic (m q : Fin 6 → ℝ) (e : Space) : Symbol :=
  fun i _ p => q i • cross e (V (m i) p)

theorem electric_smooth (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (e : Space) :
    Smooth (electric m q e) := by
  intro i
  have d : ContDiff ℝ 2 (V (m i)) := (V_smooth (pm i)).of_le (by simp)
  have v : ContDiff ℝ 2 (fun x : Space × Space => V (m i) x.2) := d.comp contDiff_snd
  exact (contDiff_const (c := q i)).smul (contDiff_const.add
    ((v.inner ℝ contDiff_const).smul contDiff_fst))

theorem magnetic_smooth (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (e : Space) :
    Smooth (magnetic m q e) := by
  intro i
  have d : ContDiff ℝ 2 (V (m i)) := (V_smooth (pm i)).of_le (by simp)
  have v : ContDiff ℝ 2 (fun x : Space × Space => V (m i) x.2) := d.comp contDiff_snd
  exact (contDiff_const (c := q i)).smul ((crossBilinear e).contDiff.comp v)

theorem charge_cont (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (e : Space) (i : Fin 6) :
    Continuous (charge m q e i) :=
  (continuous_const.mul ((V_smooth (pm i)).continuous.inner continuous_const)).neg

def multiplier (m : Fin 6 → ℝ) (b : Symbol) (w : Space) : Profile :=
  fun i => normal m b i w

def tangential (m : Fin 6 → ℝ) (b : Symbol) : Symbol := fun i w p => tangent m b i p w

def light (K : Space → ℝ) (t : ℝ) (w : Space) (c : Profile) (b : Symbol) : Weight :=
  fun i z => K (z.2.1 - (t-z.1) • w) * c i z.2.2 +
    (t-z.1) * fderiv ℝ K (z.2.1 - (t-z.1) • w) (b i w z.2.2)

def work (m q : Fin 6 → ℝ) (E B : Field) (K : Space → ℝ) (t : ℝ)
    (w : Space) (c a : Profile) : Weight :=
  fun i z => K (z.2.1 - (t-z.1) • w) *
    (c i z.2.2 + a i z.2.2 - (t-z.1) * fderiv ℝ (a i) z.2.2
      (Flight.force (m i) (q i) E B z.1 z.2).2)

theorem decomposition (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (E B : Field) (e : Smooth b) (c : Profile) (k : ContDiff ℝ 1 K)
    (t : ℝ) (w : Space) (i : Fin 6) (z : ℝ × Point) :
    light K t w c b i z - light K t w 0 (tangential m b) i z -
      stream m q E B (rayTest K t w (multiplier m b w)) i z =
    work m q E B K t w c (multiplier m b w) i z := by
  obtain ⟨s,y,p⟩ := z
  rw [light,light,work,stream]
  simp only [Flight.force,Pi.zero_apply,tangential,multiplier]
  rw [ray_deriv (a := multiplier m b w) k t w (normal_slot pm e w),Retarded.split m b i w p]
  simp only [multiplier]
  ring

end Retarded

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
