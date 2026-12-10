module

public import SpectralRegularisation.Implementation.RootBatchMomentPairSetupWork
public import SpectralRegularisation.Implementation.RootBatchMomentArenaFramesWork
public import SpectralRegularisation.Implementation.RootBatchMomentFinSumWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
open scoped BigOperators
def pairMomentAddress (a : MachineState) :=
  a.indices 192100+2*(fineMomentFeatureId a*a.indices 192101+coarseMomentFeatureId a)
def writePairMoment := sequenceProgram (program pairMomentArguments) arenaGatherAndStoreMoment
structure PairMomentOperands (a : MachineState) (n : ℕ) (u v : ℕ→ℂ) (labels positions : ℕ→ℕ) : Prop where
  count : a.indices 190483=n
  labelSpan : ∀ i,i<n → a.indices 190482+i<a.indices 31
  mapSpan : ∀ i,i<n → a.indices 192404+labels i<a.indices 31
  featureSpan : ∀ i,i<n →
    fineMomentFeatureBase a+2*(i*a.indices 192408+a.indices 192406)+2≤a.indices 31
  productSpan : ∀ i,i<n → coarseMomentProductBase a+2*positions i+2≤a.indices 31
  labelWords : ∀ i,i<n → a.memory (a.indices 190482+i)=(labels i:ℝ)
  mapWords : ∀ i,i<n → a.memory (a.indices 192404+labels i)=(positions i:ℝ)
  featureWords : ∀ i,i<n → NLAPolynomialDegree.readComplex a.memory
    (fineMomentFeatureBase a+2*(i*a.indices 192408+a.indices 192406)) 0=u i
  productWords : ∀ i,i<n → NLAPolynomialDegree.readComplex a.memory
    (coarseMomentProductBase a+2*positions i) 0=v i
theorem PairMomentOperands.prepare {a f : MachineState} {n : ℕ} {u v : ℕ→ℂ} {labels positions : ℕ→ℕ}
    (d : PairMomentOperands a n u v labels positions) (cfg : PairMomentPrepared a f) :
    MomentOperands f n u v labels positions := by
  have feature (i : ℕ) : mappedDotFeatureAt f i=
      fineMomentFeatureBase a+2*(i*a.indices 192408+a.indices 192406) := by
    simp only [mappedDotFeatureAt,cfg.features,cfg.width,cfg.column]
  constructor
  · exact cfg.count.trans d.count
  · intro i hi;rw [cfg.labels,cfg.front];exact d.labelSpan i hi
  · intro i hi;rw [cfg.inverse,cfg.front];exact d.mapSpan i hi
  · intro i hi;rw [feature,cfg.front];exact d.featureSpan i hi
  · intro i hi;rw [cfg.product,cfg.front];exact d.productSpan i hi
  · intro i hi;rw [cfg.memory,cfg.labels];exact d.labelWords i hi
  · intro i hi;rw [cfg.memory,cfg.inverse];exact d.mapWords i hi
  · intro i hi;rw [cfg.memory,feature];exact d.featureWords i hi
  · intro i hi;rw [cfg.memory,cfg.product];exact d.productWords i hi

theorem write_pair_moment (a : MachineState) (pc : a.pc=0) (n : ℕ)
    (u v : ℕ→ℂ) (labels positions : ℕ→ℕ) (inputs : PairMomentOperands a n u v labels positions) :
    ∃ t f,execute writePairMoment t a=some f ∧ Halted writePairMoment f ∧
      t≤(∑ i∈Finset.range n,(65+11*Nat.clog 2 (labels i+1)+11*Nat.clog 2 (positions i+1)))+18*n+106 ∧
      f.indices 31=a.indices 31+4*n+2 ∧ f.indices 0=a.indices 0 ∧
      NLAPolynomialDegree.readComplex f.memory (pairMomentAddress a) 0=
        (8:ℂ)*(∑ i∈Finset.range n,star (u i)*v i) ∧
      (∀ x,x<a.indices 31 → x≠pairMomentAddress a → x≠pairMomentAddress a+1 → f.memory x=a.memory x) := by
  obtain ⟨setup,hs,cfg⟩ := prepare_pair_moment a pc
  generalize stateEq : run pairMomentArguments a=c at setup hs cfg
  have operands : MomentOperands c n u v labels positions := inputs.prepare cfg
  let b := {c with pc:=0}
  have db : MomentOperands b n u v labels positions := operands.transport (fun _ _=>rfl) rfl
  obtain ⟨t,g,run,hg,cost,front,original,data,mem,_,_⟩ :=
    arena_gather_and_store_moment b rfl n u v labels positions db
  have ip (k : ℕ) (member : k∈[0,192100,192101]) : c.indices k=a.indices k := by
    apply execute_keeps_index _ _ _ _ _ _ setup
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl <;> unfold programKeepsIndex <;> decide +kernel
  have address : momentArenaAddress b=pairMomentAddress a := by
    change momentArenaAddress c=pairMomentAddress a
    simp only [momentArenaAddress,pairMomentAddress,ip 192100 (by simp),ip 192101 (by simp),cfg.alpha,cfg.beta]
  let f := relocateState (program pairMomentArguments).length g
  refine ⟨29+1+t,f,execute_sequence _ _ _ _ _ _ _ setup hs run,halted_sequence _ _ _ hg,by omega,
    front.trans (by rw [cfg.front]),original.trans (ip 0 (by simp)),?_,?_⟩
  · exact (address ▸ data)
  · intro x hx h0 h1
    exact (mem x (by rwa [cfg.front]) (address ▸ h0)
      (by simpa only [address] using h1)).trans (congrFun cfg.memory x)
#print axioms PairMomentOperands.prepare
#print axioms write_pair_moment
end NLARootBatch.MomentConstruction
end
