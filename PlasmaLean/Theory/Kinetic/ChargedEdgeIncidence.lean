module

public import PlasmaLean.Theory.Kinetic.ElectricWorkSpectrum
public import PlasmaLean.Design.HotElectronAccommodation
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Wall incidence of a locally isotropic charged gas (N-289)

These reductions use the weak Gauss test, pressure differential and translated
spectra of one physical solution. The PDE minimum principle and potential-period
argument for the filled conducting solid torus are given in the companion note.
-/

public section
noncomputable section

namespace PlasmaLean.Kinetic.ChargedEdgeIncidence

open MeasureTheory Set Filter

/-- The truncated weak Gauss test. Choose sign `s = 1` or `s = -1` to make
the test vanish on the wall. The second integrand is the charge times the test. -/
theorem charge_sign {X : Type*} [MeasurableSpace X] (μ : Measure X) (ρ χ e : X → ℝ)
    {s ε : ℝ} (hε : 0 ≤ ε) (hχ : ∀ x, 0 ≤ χ x)
    (hi : Integrable (fun x => if s * ρ x < 0 then ρ x ^ 2 else 0) μ)
    (gauss : ε * (∫ x, if s * ρ x < 0 then χ x * e x ^ 2 else 0 ∂μ) =
      -(∫ x, ρ x * (if s * ρ x < 0 then ρ x else 0) ∂μ)) :
    ∀ᵐ x ∂μ, 0 ≤ s * ρ x := by
  have nonneg (x : X) : 0 ≤ (if s * ρ x < 0 then ρ x ^ 2 else 0) := by
    split <;> positivity
  have grad (x : X) : 0 ≤ (if s * ρ x < 0 then χ x * e x ^ 2 else 0) := by
    split
    · exact mul_nonneg (hχ x) (sq_nonneg _)
    · exact le_rfl
  have prod (x : X) : ρ x * (if s * ρ x < 0 then ρ x else 0) =
      (if s * ρ x < 0 then ρ x ^ 2 else 0) := by
    split <;> ring
  simp_rw [prod] at gauss
  have zero : (∫ x, if s * ρ x < 0 then ρ x ^ 2 else 0 ∂μ) = 0 := by
    linarith only [gauss, integral_nonneg (μ := μ) (f := fun x =>
      if s * ρ x < 0 then ρ x ^ 2 else 0) nonneg, mul_nonneg hε
      (integral_nonneg (μ := μ) (f := fun x => if s * ρ x < 0 then χ x * e x ^ 2 else 0) grad)]
  filter_upwards [(integral_eq_zero_iff_of_nonneg (f := fun x =>
    if s * ρ x < 0 then ρ x ^ 2 else 0) nonneg hi).mp zero] with x hx
  by_contra! bad
  simp [bad] at hx
  simp [hx] at bad

/-- The finite-momentum pressure integration by parts keeps the endpoint of
the band. On the full massive-particle spectrum its limit vanishes by decay. -/
theorem pressure_radial_band {R : ℝ} (F dF : ℝ → ℝ)
    (der : ∀ r, HasDerivAt F (dF r) r) (hi : IntervalIntegrable dF volume 0 R) :
    -(∫ r in 0..R, r ^ 3 * dF r) =
      (∫ r in 0..R, 3 * r ^ 2 * F r) - R ^ 3 * F R := by
  have hw (r : ℝ) : HasDerivAt (fun p : ℝ => p * p ^ 2) (3 * r ^ 2) r := by
    simpa only [show (fun p : ℝ => p * p ^ 2) = (fun p => p ^ 3) from by funext p; ring,
      Nat.cast_ofNat, Nat.reduceSub] using hasDerivAt_pow 3 r
  have h := IsotropicChargeRigidity.radial_band (cut := R) (fun r => r ^ 2)
    (fun r => 3 * r ^ 2) F dF hw der
    ((by fun_prop : Continuous (fun r : ℝ => 3 * r ^ 2)).intervalIntegrable 0 R) hi
  simpa only [show ∀ x : ℝ, x * x ^ 2 = x ^ 3 from fun x => by ring] using h

/-- Differentiate the signed sum of species pressures when their individual
directional derivatives are the electric body force density. -/
theorem signed_pressure_gradient {ι : Type*} [Fintype ι] (q n dp : ι → ℝ)
    {field : ℝ} (moment : ∀ i, dp i = q i * n i * field) :
    ∑ i, q i * dp i = (∑ i, q i ^ 2 * n i) * field := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [moment]; ring

/-- For any two coordinate directions, symmetry of the Hessian of the
signed pressure and alignment of the gradient of its positive factor force
the corresponding component of electric curl to vanish. -/
theorem curl_component {N a ex ey dNx dNy dxEy dyEx : ℝ} (hN : 0 < N)
    (hx : dNx = a * ex) (hy : dNy = a * ey)
    (symmetric : dNx * ey + N * dxEy = dNy * ex + N * dyEx) : dxEy = dyEx := by
  rw [hx, hy] at symmetric
  exact mul_left_cancel₀ hN.ne' (by linarith only [symmetric, mul_right_comm a ex ey] :
    N * dxEy = N * dyEx)

/-- A component whose interior frontier lies at the higher threshold cannot
miss the material wall if its boundary minimum is no larger than its core value. -/
theorem sublevel_access {X : Type*} [TopologicalSpace X] {C wall : Set X}
    {U : X → ℝ} {x : X} {threshold : ℝ} (strict : U x < threshold)
    (level : ∀ y ∈ frontier C, y ∉ wall → U y = threshold)
    (minimum : ∃ y ∈ frontier C, U y ≤ U x) : ∃ y ∈ closure C, y ∈ wall := by
  obtain ⟨y, hy, low⟩ := minimum
  refine ⟨y, frontier_subset_closure hy, ?_⟩
  by_contra missing
  linarith only [low, strict, level y hy missing]

/-- The shifted spectrum extends from a connected accessible component to each
contact with its closure. No prescribed path to a specific boundary point is needed. -/
theorem spectrum_at_contact {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set X} (G : X → ℝ) (hC : IsOpen C) (conn : IsPreconnected C)
    (smooth : DifferentiableOn ℝ G C) (trace : ContinuousOn G (closure C))
    (shell : C.EqOn (fderiv ℝ G) 0) {x y : X} (hx : x ∈ C) (hy : y ∈ closure C) :
    G y = G x := by
  have eq : C.EqOn G (fun _ => G x) := fun _ hz =>
    hC.is_const_of_fderiv_eq_zero conn smooth shell hz hx
  exact eq.of_subset_closure trace continuousOn_const subset_closure Subset.rfl hy

/-- Angular projection and change from radial momentum to kinetic energy leave
this polynomial weight, up to the positive constant π/c². -/
def fluxWeight (M K : ℝ) : ℝ := K ^ 2 * (K + 2 * M)

/-- Any nonnegative work shift from core to wall increases the one-way kinetic
energy integral. The unshifted low-energy wall population is unrestricted. -/
theorem translated_incidence (core wall : ℝ → ℝ) {M W : ℝ} (hM : 0 ≤ M) (hW : 0 ≤ W)
    (hw : ∀ K > 0, 0 ≤ wall K) (eq : ∀ K > 0, wall (K + W) = core K)
    (ic : IntegrableOn (fun K => fluxWeight M K * core K) (Ioi 0))
    (iw : IntegrableOn (fun K => fluxWeight M K * wall K) (Ioi 0)) :
    (∫ K in Ioi 0, fluxWeight M K * core K) ≤ ∫ K in Ioi 0, fluxWeight M K * wall K := by
  let f := fun K => fluxWeight M K * wall K
  have incl : Ioi W ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hW
  have pre : (fun K : ℝ => K + W) ⁻¹' Ioi W = Ioi 0 := by ext x; simp
  have mp := measurePreserving_add_right (volume : Measure ℝ) W
  have emb := measurableEmbedding_addRight W
  have is : IntegrableOn (f ∘ (· + W)) (Ioi 0) := by
    rw [← pre, mp.integrableOn_comp_preimage emb]
    exact iw.mono_set incl
  have shifted := mp.setIntegral_preimage_emb emb f (Ioi W)
  rw [pre] at shifted
  calc
    _ ≤ ∫ K in Ioi 0, f (K + W) := by
      apply setIntegral_mono_on ic is measurableSet_Ioi
      intro K hK
      have hk : 0 < K := hK
      have hkW : 0 < K + W := by positivity
      dsimp [f]
      rw [← eq K hk]
      apply mul_le_mul_of_nonneg_right _ (hw _ hkW)
      unfold fluxWeight
      gcongr <;> linarith
    _ = ∫ K in Ioi W, f K := shifted
    _ ≤ _ := by
      apply setIntegral_mono_set iw _ (Eventually.of_forall fun _ hK => incl hK)
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi]
        with K hK
      have hk : 0 < K := hK
      exact mul_nonneg (by unfold fluxWeight; positivity) (hw K hk)

/-- Either a deuteron or an electron with these pressure-temperature and density
floors already exceeds 28.6 GW/m² in its local isotropic half-range moment. -/
theorem hot_core_incidence {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (s y : X → ℝ) {M n : ℝ} (hM : 0 ≤ M) (cap : M ≤ 1900000)
    (density : 4 * 10 ^ 19 ≤ n) (hs : Integrable s μ)
    (hi : Integrable (fun x => s x * y x) μ)
    (shell : ∀ᵐ x ∂μ, 0 ≤ y x ∧ y x < 1 ∧ s x * (1 - y x ^ 4) = 4 * M * y x ^ 2)
    (pressure : 30 ≤ ∫ x, s x ∂μ) :
    28.6 * 10 ^ 9 < n * (1.602176634 / 10 ^ 16) * 299792458 / 4 *
      ∫ x, s x * y x ∂μ := by
  have h := Design.HotElectronAccommodation.radial_moment μ s y hM (z := 0.002)
    (by norm_num) (by norm_num) hs hi shell
  have bound : 0.05959 ≤ ∫ x, s x * y x ∂μ := by linarith only [h, pressure, cap]
  calc
    _ < (4 * 10 ^ 19 : ℝ) * (1.602176634 / 10 ^ 16) * 299792458 / 4 * 0.05959 := by
      norm_num
    _ ≤ _ := by gcongr

/-- A wall cap on the gross one-way kinetic incidence in the same history
cannot pass the existing finite pulse contract under these two comparisons. -/
theorem no_gross_flux_goal {s : Contract.PulseSpec} {h : Contract.PulseHistory s.duration}
    {t corePower : ℝ} (ht : t ∈ Icc 0 s.duration) (hot : 28.6 * 10 ^ 9 < corePower)
    (material : corePower ≤ h.wallHeatFlux t) (cap : (s.wallFluxLimit : ℝ) ≤ 28.6 * 10 ^ 9) :
    ¬ Contract.FinitePulsePerformance s h := by
  intro met
  have wall := ((met.maintained.2.wall t ht).2).2
  linarith only [wall, hot, material, cap]

end PlasmaLean.Kinetic.ChargedEdgeIncidence
