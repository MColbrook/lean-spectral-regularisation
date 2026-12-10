module

public import SpectralRegularisation.Implementation.DiscriminantPhaseLayoutSetupWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLADiscriminantPhaseLayoutPrefix
open DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend NLAPolynomialDegree
open NLADiscriminantPhaseLayout NLADiscriminantPhaseLayoutSetup NLAExponentialWeightCoefficientProgram

structure PrefixOutput (layout : Layout) (gClock : ℝ) (k n B K gs F ticks : ℕ)
    (p q g : Polynomial ℂ) (scale : ℂ) (s v : MachineState) : Prop where
  execution : execute (layoutProgram layout k) ticks s=some v
  pc : v.pc=(beforePhase layout).length
  scale_ne_zero : scale≠0
  identity : ∀ t,(p-Polynomial.C t*q).discr=scale*g.eval t
  count_positive : 0<K
  count_bound : K ≤ 4*n+3
  source_after : B ≤ gs
  source_end : gs+2*K ≤ F
  degree : g.degree<(K:WithBot ℕ)
  words : ∀ i<K,readComplex v.memory gs i=g.coeff i
  nonzero_at_zero : g.eval 0≠0
  sharp_degree : g.natDegree ≤ 2*n-2
  count : v.indices 40300=K
  source : v.indices 40301=gs
  arena : v.indices 40302=F
  c0 : coefficientInput v=coefficientInput s
  radius : v.registers 43=s.registers 43
  memory : ∀ x : ℕ,x<B ∨ F ≤ x → v.memory x=s.memory x
  metadata : ∀ i : ℕ,40400 ≤ i → i≠40510 → v.indices i=s.indices i
  reals : ∀ i : ℕ,73 ≤ i → v.registers i=s.registers i
  clock : (ticks:ℝ) ≤ gClock+10

theorem prefix_after_kernel (layout : Layout) (gClock : ℝ) (k n B : ℕ) (p q g : Polynomial ℂ)
    (scale : ℂ) (s u : MachineState) (tg : ℕ) (hp : s.pc=0)
    (heG : execute (embedProgram cachePrefix layout.kernel
      (setupBlock layout++restoreTail layout++phaseTail layout k) (gStop layout)) tg (cacheState s)=some u)
    (hsG : (embedProgram cachePrefix layout.kernel
      (setupBlock layout++restoreTail layout++phaseTail layout k) (gStop layout))[u.pc]?=some (gStop layout))
    (hScale : scale≠0) (hIdentity : ∀ t,(p-Polynomial.C t*q).discr=scale*g.eval t)
    (hKpos : 0<u.indices 0) (hKbound : u.indices 0 ≤ 4*n+3)
    (hBase : B ≤ u.indices 16) (hGEnd : u.indices 16+2*u.indices 0 ≤ u.indices 17)
    (hGdegree : g.degree<(u.indices 0:WithBot ℕ))
    (hGWords : ∀ i<u.indices 0,readComplex u.memory (u.indices 16) i=g.coeff i)
    (hGzero : g.eval 0≠0) (hGsharp : g.natDegree ≤ 2*n-2)
    (hmG : ∀ x : ℕ,x<B ∨ u.indices 17 ≤ x → u.memory x=s.memory x)
    (hiG : ∀ i : ℕ,34600 ≤ i → u.indices i=s.indices i)
    (hrG : ∀ i : ℕ,70 ≤ i → u.registers i=(cacheState s).registers i)
    (htG : (tg:ℝ) ≤ gClock) :
    ∃ K gs F ticks v,PrefixOutput layout gClock k n B K gs F ticks p q g scale s v := by
  have heC : execute (layoutProgram layout k) 3 s=some (cacheState s) := cache_execute layout k s hp
  rw [←as_g_embed] at heG hsG
  let u1:=gJump layout u
  have heJ : execute (layoutProgram layout k) 1 u=some u1 := gReturn_execute layout k u hsG
  let v:=prepared layout u1
  have heS : execute (layoutProgram layout k) 6 u1=some v := setup_execute layout k u1 rfl
  obtain ⟨hvK,hvS,hvB⟩:=prepared_layout layout u1 (by simp [u1,gJump])
  have hmV : v.memory=u.memory := prepared_memory layout u1
  refine ⟨u.indices 0,u.indices 16,u.indices 17,3+tg+1+6,v,?_⟩
  constructor
  · rw [execute_add,execute_add,execute_add,heC,Option.bind_some,heG,Option.bind_some,heJ,Option.bind_some];exact heS
  · simp [v,prepared,beforePhase_length]
  · exact hScale
  · exact hIdentity
  · exact hKpos
  · exact hKbound
  · exact hBase
  · exact hGEnd
  · exact hGdegree
  · simpa only [hmV] using hGWords
  · exact hGzero
  · exact hGsharp
  · exact hvK
  · exact hvS
  · exact hvB
  · apply Complex.ext <;> simp [coefficientInput,v,prepared,NLANaturalIndexCode.run_reals,u1,gJump,
      hrG 70 (by decide),hrG 71 (by decide),cacheState]
  · simp [v,prepared,NLANaturalIndexCode.run_reals,u1,gJump,hrG 72 (by decide),cacheState]
  · intro x hx;exact (congrFun hmV x).trans (hmG x hx)
  · intro i hi hne
    rw [prepared_high layout u1 i hi]
    change (Function.update u.indices 40510 0) i=s.indices i
    rw [Function.update_of_ne hne]
    exact hiG i (by omega)
  · intro i hi
    simp [v,prepared,NLANaturalIndexCode.run_reals,u1,gJump,hrG i (by omega),cacheState,
      Function.update_of_ne (by omega : i≠20),Function.update_of_ne (by omega : i≠21),
      Function.update_of_ne (by omega : i≠43),Function.update_of_ne (by omega : i≠70),
      Function.update_of_ne (by omega : i≠71),Function.update_of_ne (by omega : i≠72)]
  · push_cast
    linarith only [htG]

end NLADiscriminantPhaseLayoutPrefix
