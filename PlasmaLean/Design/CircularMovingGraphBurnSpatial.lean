/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnContractPulse

/-! # Uniform margins around nominal layers -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Burn.Operating

open MeasureTheory Set Bath.Burn PlasmaLean.Contract
open scoped NNReal

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {q : ℝ} {k : X × Y → ℝ} {u : ℝ → X → ℝ} {v : ℝ → Y → ℝ}
  {K : X → ℝ} {J : Y → ℝ} {H : X × Y → ℝ} {x : ℝ → State}

omit [IsProbabilityMeasure ν] in
private theorem ion_high {t} (d : Depletion μ ν q 10 k u v) (f : Launch μ K)
    (ht : t ∈ I) (lo : 0.8645 < ∫ z, u t z ∂μ) :
    2/3 * ((∫ z, K z * u t z ∂μ) / (∫ z, u t z ∂μ)) ≤ 18 := by
  have h : (∫ z, K z * u t z ∂μ) ≤ 22.5 :=
    (integral_mono_of_nonneg (ae_of_all _ fun z =>
      mul_nonneg (f.window z).1 ((d.du t ht).2 z)) f.integrable (ae_of_all _ fun z =>
        mul_le_of_le_one_right (f.window z).1 (d.upper ht z))).trans_eq f.mean
  rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < ∫ z, u t z ∂μ)]
  linarith

variable {a b : Layer} {g : Geometry} {h : PulseHistory 10}

theorem Nominal.margin (ha : Nominal q a) {t} (ht : t ∈ I) (i : PulseSpecies) :
    a.temp i t ∈ Icc 10.2 21.8 := by
  obtain ⟨_,_,_,_,c,e,_⟩ := ha
  obtain ⟨p,r,_⟩ := c.performance (by norm_num)
  obtain ⟨du,dv,tu,tv,te,_⟩ := r t ht
  rw [e]
  cases i
  · unfold temperatures
    constructor <;> linarith [ion_high c.d c.first ht du]
  · unfold temperatures
    constructor <;> linarith [ion_high c.d.flip c.second ht dv]
  · unfold temperatures
    constructor <;> linarith [(p.bounds t ht).temp.2.1]

theorem Layer.number_margin (a : Layer) {t} (ht : t ∈ I) (i : PulseSpecies) :
    charge i + 0.001 ≤ number i (a.x t) := by
  obtain ⟨f,e,_⟩ := (a.pulse.bounds t ht).numbers
  cases i <;> simp only [charge,number] <;> linarith

theorem Layer.energy_margin (a : Layer) {t} (ht : t ∈ I) :
    38.3 ≤ (a.x t).thermal := by
  have b := a.pulse.bounds t ht
  unfold State.thermal State.WE
  linarith [b.alpha.2,b.fast.2]

/-- One-sided errors against a fixed pair of reference states. All cut errors
use the original launch count, so that a missing initial collar counts as error.
Energy is in joules, power in watts, temperatures in keV and density in m⁻³. -/
structure SpatialErrors (g : Geometry) (a b : Layer) (h : PulseHistory 10) : Prop where
  heat : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ I, (region g a b r).energy t -
    0.3*Fusion.keV*g.count r ≤ (h.volume r).energy t
  particles : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ I, ∀ i, (species g a b r i).inventory t -
    0.001*g.count r ≤ ((h.volume r).species i).inventory t
  density : ∀ r ∈ Icc (0:ℝ) (g.θ/2), ∀ t ∈ I, ∀ i, (species g a b r i).density t -
    5*10^17 ≤ ((h.volume r).species i).density t
  core : ∀ r ∈ Icc (0:ℝ) (g.θ/2), ∀ t ∈ I, ∀ i, (species g a b r i).temperature t -
    0.2 ≤ ((h.volume r).species i).temperature t
  edge : ∀ t ∈ I, ∀ i, ((h.volume 1).species i).temperature t ≤
    (species g a b 1 i).temperature t + 0.2
  power : ∀ t ∈ I, (h.volume 1).aux.rate t ≤ (region g a b 1).aux.rate t +
    0.01*Fusion.keV*g.count 1
  nuclear : (region g a b 1).fusion.total 10 - 3*Fusion.keV*g.count 1 ≤ h.fusion.total 10


/-- Volume integrals of nonnegative sources on nested measurable cuts.
The spatial measure and source are the same across all cuts at a fixed time. -/
def PositiveInput (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∃ μ : Measure (EuclideanSpace ℝ (Fin 3)), ∃ U : ℝ → Set (EuclideanSpace ℝ (Fin 3)), ∃ w : (EuclideanSpace ℝ (Fin 3)) → ℝ,
    MonotoneOn U (Ioc (0:ℝ) 1) ∧ IntegrableOn w (U 1) μ ∧
    (∀ᵐ x ∂μ, 0 ≤ w x) ∧
    ∀ r ∈ Ioc (0:ℝ) 1, MeasurableSet (U r) ∧ f r t = ∫ x in U r, w x ∂μ

theorem PositiveInput.bound {f} (p : PositiveInput f) {r t}
    (hr : r ∈ Ioc (0:ℝ) 1) (ht : t ∈ I) : f r t ∈ Icc 0 (f 1 t) := by
  obtain ⟨μ,U,w,m,i,n,e⟩ := p t ht
  have one : (1:ℝ) ∈ Ioc (0:ℝ) 1 := right_mem_Ioc.mpr one_pos
  rw [(e r hr).2,(e 1 one).2]
  exact ⟨integral_nonneg_of_ae (ae_restrict_of_ae n),
    setIntegral_mono_set i (ae_restrict_of_ae n) (Filter.Eventually.of_forall (fun _ hu => m hr one hr.2 hu))⟩

/-- Required exact spatial accounting. Signed fluxes need not vanish.
The fast number ledger splits cumulative births into remaining stock,
transfers and escapes. The wall is a separate plant assumption. -/
structure SpatialLedger (g : Geometry) (h : PulseHistory 10) : Prop where
  heat : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ I,
    (h.volume r).energy t = (h.volume r).energy 0 + (h.volume r).remainingHeat t -
      (h.volume r).neoEnergy t
  particles : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ I, ∀ i,
    let p := (h.volume r).species i
    p.inventory t = p.inventory 0 + (h.volume r).remainingParticles i t - p.neoParticles.total t
  auxiliary : PositiveInput (fun r t => (h.volume r).aux.rate t)
  alpha : PositiveInput (fun r t => (h.volume r).alphaDep.rate t)
  radiation : PositiveInput (fun r t => (h.volume r).radiation.rate t)
  fusion : PositiveInput (fun r t => (h.volume r).fusion.rate t)
  fueling : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ I, ∀ i, ((h.volume r).species i).fueling.rate t = 0
  fast : ∀ t ∈ I, ∃ N J X : ℝ, 0 ≤ N ∧ 0 ≤ J ∧ 0 ≤ X ∧
    h.fusion.total t = Fusion.fusionEnergy * (N+J+X) ∧
    (h.volume 1).alphaDep.total t ≤ 3422.5*Fusion.keV*J
  startup : ∃ n ∈ Ioc (0:ℝ) (g.count 1), (h.startupAbsorbed : ℝ) = 50*Fusion.keV*n
  plant : ∃ p : Plant, p.Safe ∧ h.wallTemperature = p.temp ∧ h.wallHeatFlux = p.flux ∧
    h.drawnCycleElectric = p.drawn ∧ h.grossCycleElectric = 0

theorem SpatialErrors.transport (err : SpatialErrors g a b h) (l : SpatialLedger g h) :
    FinitePulseTransport (spec g) h := by
  refine .of_profile_floors l.heat l.particles ?_ ?_
  · intro r hr t ht
    obtain ⟨c,s⟩ := g.weights hr
    have cc := mul_nonneg joule.le c.1
    have ss := mul_nonneg joule.le s.1
    refine le_trans ?_ (err.heat r hr t ht)
    change ((38*Fusion.keV*g.count r).toNNReal : ℝ) ≤ _
    rw [Real.coe_toNNReal (38*Fusion.keV*g.count r) (mul_nonneg (mul_nonneg (by norm_num) joule.le) (add_nonneg c.1 s.1))]
    simp only [region, Geometry.count]
    linarith only [mul_le_mul_of_nonneg_left (a.energy_margin ht) cc,
      mul_le_mul_of_nonneg_left (b.energy_margin ht) ss]
  · intro r hr t ht i
    obtain ⟨c,s⟩ := g.weights hr
    have pi : 0 ≤ charge i := by cases i <;> norm_num [charge]
    refine le_trans ?_ (err.particles r hr t ht i)
    change ((charge i*g.count r).toNNReal : ℝ) ≤ _
    rw [Real.coe_toNNReal (charge i*g.count r) (mul_nonneg pi (add_nonneg c.1 s.1))]
    simp only [species,Geometry.count]
    linarith only [mul_le_mul_of_nonneg_left (a.number_margin ht i) c.1,
      mul_le_mul_of_nonneg_left (b.number_margin ht i) s.1]

end PlasmaLean.Circular.Construction.Flow.Persist.Burn.Operating
