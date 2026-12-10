module

public import SpectralRegularisation.Implementation.RootBatchMomentSingletonBetaStateWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.MomentGeometry
theorem advance_singleton_beta {k q b : ℕ} {xs : List (Fin k)} {a s : MachineState}
    (inv : SingletonBetaPrefix xs a b s) (less : b<q)
    (injective : Function.Injective (fun i : Fin xs.length=>xs[i.val].val))
    (positive : 0<a.indices 192101) (count : a.indices 192403=xs.length)
    (columns : singletonCoarseFeatureBase a+q≤a.indices 192101)
    (words : StoredOrdinals xs (a.indices 190480) a.memory)
    (listRoom : a.indices 190480+xs.length≤a.indices 192100)
    (products : ∀ beta,beta<q → singletonBetaProductBase a beta+2*xs.length≤a.indices 192100) :
    ∃ t f,execute singletonBetaStep t {s with pc:=0}=some f ∧ Halted singletonBetaStep f ∧
      t≤xs.length*(58+11*Nat.clog 2 (k+1))+6 ∧ SingletonBetaPrefix xs a (b+1) f := by
  let s0:={s with pc:=0}
  have now : SingletonBetaPrefix xs a b s0:=⟨inv.count,inv.indices,inv.registers,inv.done,inv.unchanged⟩
  have sourceWords : StoredOrdinals xs (s0.indices 190480) s0.memory := by
    rw [now.indices 190480 (by decide +kernel)]
    intro i hi
    rw [now.frozen _ (by omega)]
    exact words i hi
  obtain ⟨u,g,ex,hg,cost,inner⟩:=write_all_singleton_rows xs s0 rfl injective
    (by rw [now.indices 192101 (by decide +kernel)];exact positive)
    ((now.indices 192403 (by decide +kernel)).trans count) sourceWords
    (by rw [now.indices 190480 (by decide +kernel),now.indices 192100 (by decide +kernel)];exact listRoom)
    (by rw [now.product,now.indices 192100 (by decide +kernel)];exact products b less)
  let g0:={g with pc:=0}
  obtain ⟨advance,ha,_⟩:=program_correct advanceSingletonBeta g0 rfl
  let f:=relocateState allSingletonRows.length (run advanceSingletonBeta g0)
  have fm:f.memory=g.memory:=run_memory _ _
  have counter:g.indices 192405=b:=(inner.indices 192405 (by decide +kernel)).trans now.count
  have all:execute singletonBetaStep (u+1+2) s0=some f:=execute_sequence _ _ _ _ _ _ _ ex hg advance
  obtain ⟨ix,re⟩:=singleton_beta_frames all
  refine ⟨u+1+2,f,all,halted_sequence _ _ _ ha,by omega,?_⟩
  constructor
  · change (run advanceSingletonBeta g0).indices 192405=b+1
    simp [advanceSingletonBeta,run,applyAssignment,destination,value,g0,counter]
  · intro z outside;exact (ix z outside).trans (now.indices z outside)
  · intro z outside;exact (re z outside).trans (now.registers z outside)
  · intro beta done i
    rw [fm]
    by_cases current : beta=b
    · subst beta
      have oldRead : NLAPolynomialDegree.readComplex s0.memory (coarseMomentProductBase s0) i.val=
          NLAPolynomialDegree.readComplex a.memory (singletonBetaProductBase a b) i.val := by
        rw [now.product]
        have room:=products b less
        have hi:=i.isLt
        have r0:=now.frozen (singletonBetaProductBase a b+2*i.val) (by omega)
        have r1:=now.frozen (singletonBetaProductBase a b+2*i.val+1) (by omega)
        simp only [Nat.add_assoc] at r1
        simp only [NLAPolynomialDegree.readComplex,Nat.add_assoc,r0,r1]
      have stored:=inner.done i i.isLt
      rw [now.address,now.registers 192520 (by decide +kernel),oldRead] at stored
      exact stored
    · have old:beta<b:=by omega
      have retained (x : ℕ) (location : x=singletonBetaMomentAddress a beta xs[i.val].val ∨
          x=singletonBetaMomentAddress a beta xs[i.val].val+1) : g.memory x=s0.memory x := by
        apply inner.unchanged x
        intro j _
        rw [now.address]
        have apart:=matrix_column_word_separation (a.indices 192100) (a.indices 192101)
          (a.indices 192104+xs[i.val].val) (a.indices 192104+xs[j.val].val)
          (singletonCoarseFeatureBase a+beta) (singletonCoarseFeatureBase a+b)
          (by omega) (by omega) (by omega)
        change singletonBetaMomentAddress a beta xs[i.val].val+2≤singletonBetaMomentAddress a b xs[j.val].val ∨
          singletonBetaMomentAddress a b xs[j.val].val+2≤singletonBetaMomentAddress a beta xs[i.val].val at apart
        rcases location with rfl|rfl <;>rcases apart with lower|upper <;>constructor <;>omega
      have r0:=retained _ (Or.inl rfl)
      have r1:=retained _ (Or.inr rfl)
      have same : NLAPolynomialDegree.readComplex g.memory (singletonBetaMomentAddress a beta xs[i.val].val) 0=
          NLAPolynomialDegree.readComplex s0.memory (singletonBetaMomentAddress a beta xs[i.val].val) 0 := by
        simp only [NLAPolynomialDegree.readComplex,Nat.mul_zero,Nat.add_zero,r0,r1]
      exact same.trans (now.done beta old i)
  · intro x away
    rw [congrFun fm x]
    exact (inner.unchanged x (fun i _=>by simpa only [now.address] using away b (by omega) i)).trans
      (now.unchanged x (fun beta old i=>away beta (by omega) i))
#print axioms advance_singleton_beta
end NLARootBatch.MomentConstruction
end
