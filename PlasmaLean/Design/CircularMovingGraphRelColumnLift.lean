/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnFreeAE
public import PlasmaLean.Design.CircularMovingGraphRelColumnLimit

/-! # Lifting weakly identified line fields to the physical column -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open Cone

theorem line_ae {A : ℝ} {p : ℝ × ℝ → Prop}
    (h : ∀ᵐ z ∂Planar.slab A, p z) :
    ∀ᵐ z ∂(volume.restrict (Ioc 0 A)).prod (volume : Measure Space), p (z.1,z.2 2) := by
  have a := (WithLp.volume_preserving_ofLp Tangent ℝ).comp Lateral.split.measurePreserving
  rw [Measure.volume_eq_prod] at a
  have b := (MeasurePreserving.id (volume.restrict (Ioc 0 A))).prod
    (Measure.measurePreserving_swap.comp a)
  have c := (measurePreserving_prodAssoc (volume.restrict (Ioc 0 A)) (volume : Measure ℝ) (volume : Measure Tangent)).symm _
  exact (c.comp b).quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae h)

open Flight Flight.Species

variable {T R W A b S : ℝ} {H : ℝ → Space} {Hm Hp : Space}
    {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i} {M N P : ℝ}
    {ρ h t : ℕ → ℝ} {G : ℕ → ℝ → Total → Total} {p : 0 ≤ T} {k : ℕ → MaxwellGroup.Kernel}
    {x₀ : ℕ → Total} {u : ℕ → History T} {f : ℕ → ℝ → Total}
    {v : MemLp (traceField axis W H) 2 volume}
    (r : ∀ n, Model m q pm (k n) p noField axis W (ρ n) M N P R (G n)
      (x₀ n) (RelBackground.coilState v) (u n) (f n))
    (unit : ∀ n, (k n).UnitAt (h n)) (small : ∀ n, h n ≤ 1)
    (tangent : ∀ y, H y 2 = 0) (step : ∀ y, H y = if y < 0 then Hm else Hp)
    (wide : (R+T+T+1)+T+2+2*(R+T+T+1) ≤ W)
    (shrink : Tendsto h atTop (𝓝 0))
    {φ : ℕ → ℕ} (mono : StrictMono φ)
    (le : ∀ n, t n ≤ T) (lim : Tendsto t atTop (𝓝 S))
    {Y : Screen} {J : ℝ × ℝ → Space}
    (conv : TendstoLocallyUniformly (fun n => stopField (r (φ n)).signal (t (φ n))) Y atTop)
    (id : ∀ᵐ z ∂Planar.slab S, Y z =
      (Planar.Line.electric 0 J z,Planar.Line.magnetic 0 J z))

include unit small tangent step wide shrink mono le lim conv id

theorem lifted_fields (pr : 0 ≤ R) (hb : b ≤ R+T) (ha : A < S) :
    ∀ᵐ z ∂(volume.restrict (Ioc 0 A)).prod (volume.restrict (ball (0:Space) b)),
      Tendsto (fun n => ((E (k (φ n)) p (u (φ n))).val z.1 z.2,
        (B (k (φ n)) p noField (u (φ n))).val z.1 z.2)) atTop
        (𝓝 (Planar.Line.electric H J (z.1,z.2 2),Planar.Line.magnetic H J (z.1,z.2 2))) := by
  have hw : R+2*T < W := by linarith
  have ht : S ≤ T := le_of_tendsto lim (Eventually.of_forall le)
  have hh : (Ioc 0 A ×ˢ ball (0:Space) b) ⊆ freeSlab T R :=
    prod_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (ha.le.trans ht)))
      (ball_subset_closedBall.trans (closedBall_subset_closedBall hb))
  have i := incoming_ae (T:=T) (R:=R) v step unit shrink hw
  have l := line_ae id
  rw [Measure.restrict_prod_eq_prod_univ,← Measure.volume_eq_prod] at l
  rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_ball),
    i.filter_mono (ae_mono (Measure.restrict_mono hh le_rfl)),
    l.filter_mono (ae_mono (Measure.restrict_mono (prod_mono
      (Ioc_subset_Ioc_right ha.le) (subset_univ _)) le_rfl))] with z hz free he
  have j := hh hz
  have a := moving_values (J:=fun n => (r (φ n)).signal) (t:=t ∘ φ) conv
    (tendsto_const_nhds (x:=(z.1,z.2 2))) ((lim.comp mono.tendsto_atTop).eventually
    (lt_mem_nhds (hz.1.2.trans_lt ha)) |>.mono fun _ h => ⟨hz.1.1.le,h.le⟩)
  rw [he] at a
  have b := a.const_add (incoming H z)
  have eq : ⟪z.2,axis⟫ = z.2 2 := by simp [axis,coord,PiLp.inner_apply]
  have goal : incoming H z + (Planar.Line.electric 0 J (z.1,z.2 2),
      Planar.Line.magnetic 0 J (z.1,z.2 2)) =
      (Planar.Line.electric H J (z.1,z.2 2), Planar.Line.magnetic H J (z.1,z.2 2)) := by
    rw [incoming,eq]
    exact Prod.ext (Planar.Line.split _ _ _).1.symm (Planar.Line.split _ _ _).2.symm
  rw [goal] at b
  apply b.congr'
  filter_upwards [mono.tendsto_atTop.eventually free] with n hn
  have v' := (r (φ n)).planar (unit _) (small _) tangent wide j.1 j.2
  rw [← hn,incoming,v'.1,v'.2,eq]
  exact Prod.ext (Planar.Line.split _ _ _).1.symm (Planar.Line.split _ _ _).2.symm

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
