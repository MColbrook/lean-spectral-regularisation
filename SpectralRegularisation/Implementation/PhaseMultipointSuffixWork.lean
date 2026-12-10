module

public import SpectralRegularisation.Implementation.PhaseMultipointPrefixWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseMultipointSuffix
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPhaseMultipointProgram NLAPhaseMultipointMetadata NLAPhaseMultipointCode
open NLAPhaseMultipointPrelude NLAPhaseMultipointGrid NLAPhaseMultipointEvaluation NLAPhaseMultipointArgmax

theorem evaluation_suffix (k N psrc B : ℕ) (hk : 2≤k) (radius : ℝ) (p : Polynomial ℂ)
    (hpDegree : p.degree<(N:WithBot ℕ)) (hPBefore : psrc+2*N≤B)
    (s : MachineState) (hp : s.pc=address k 4) (hCache : Cache N psrc B s)
    (hPWords : ∀ i : ℕ, i<N → NLAPolynomialDegree.readComplex s.memory psrc i=p.coeff i)
    (hPoints : ∀ i : ℕ, i<sampleCount N → NLAPolynomialDegree.readComplex s.memory B i=
      NLACayleyGridMachine.flatSample (mesh N) radius i) :
    ∃ ticks f j,execute (phaseProgram k) ticks s=some f ∧ Halted (phaseProgram k) f ∧
      f.pc=address k 8+6 ∧
      ticks≤NLAPolynomialMultipointExecution.multipointClock k N (sampleCount N)+12*sampleCount N+25 ∧
      j<sampleCount N ∧ f.indices 1=j ∧
      (⟨f.registers 4,f.registers 5⟩:ℂ)=NLACayleyGridMachine.flatSample (mesh N) radius j ∧
      (∀ i : ℕ, i<sampleCount N → ‖p.eval (NLACayleyGridMachine.flatSample (mesh N) radius i)‖≤
        ‖p.eval (⟨f.registers 4,f.registers 5⟩:ℂ)‖) ∧
      (∀ z : ℕ, z<evaluationArena N B ∨ evaluationEnd k N B≤z → f.memory z=s.memory z) ∧
      (∀ i : ℕ, 38100 ≤ i → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 41 ≤ r → f.registers r=s.registers r) := by
  have keepsM : ∀ a∈multipointAssignments,destination a∉cacheSlots := by simp [multipointAssignments,destination,cacheSlots]
  have writesM : ∀ a∈multipointAssignments,destination a<38100 := by simp [multipointAssignments,destination]
  obtain ⟨u,he0,hpu,hcu,hmu,hru,hiu,hiuHigh⟩:=assignments_execute k N psrc B 4 5 multipointAssignments
    (by decide) rfl keepsM writesM s hp hCache
  have he0' : execute (phaseProgram k) 6 s=some u := by simpa only [multipointAssignments_length] using he0
  have hc0 : Cache N psrc B {s with pc:=0} := cache_transfer_slots N psrc B s _ hCache (by intro i hi;rfl)
  obtain ⟨rN,rCount,rP,rSource,rArena⟩:=multipoint_ready N psrc B {s with pc:=0} hc0
  have uN : u.indices 0=N := by rw [hiu];exact rN
  have uCount : u.indices 1=sampleCount N := by rw [hiu];exact rCount
  have uP : u.indices 15=psrc := by rw [hiu];exact rP
  have uSource : u.indices 16=B := by rw [hiu];exact rSource
  have uArena : u.indices 17=evaluationArena N B := by rw [hiu];exact rArena
  have uWords : ∀ i : ℕ, i<N → NLAPolynomialDegree.readComplex u.memory psrc i=p.coeff i := by simpa only [hmu] using hPWords
  have uPoints : ∀ i : ℕ, i<sampleCount N → NLAPolynomialDegree.readComplex u.memory B i=
      NLACayleyGridMachine.flatSample (mesh N) radius i := by simpa only [hmu] using hPoints
  obtain ⟨t1,v,he1,hpv,ht1,hcv,hvalues,hcoeffs,hpoints,hframe,hiv,hrv⟩:=multipoint_call k N psrc B hk radius p hpDegree hPBefore
    u hpu hcu uN uCount uP uSource uArena uWords uPoints
  have keepsA : ∀ a∈argmaxAssignments,destination a∉cacheSlots := by simp [argmaxAssignments,destination,cacheSlots]
  have writesA : ∀ a∈argmaxAssignments,destination a<38100 := by simp [argmaxAssignments,destination]
  obtain ⟨w,he2,hpw,hcw,hmw,hrw,hiw,hiwHigh⟩:=assignments_execute k N psrc B 6 7 argmaxAssignments
    (by decide) rfl keepsA writesA v hpv hcv
  have he2' : execute (phaseProgram k) 4 v=some w := by simpa only [argmaxAssignments_length] using he2
  have hcv0 : Cache N psrc B {v with pc:=0} := cache_transfer_slots N psrc B v _ hcv (by intro i hi;rfl)
  obtain ⟨wCount,wBase,wCacheOut⟩:=argmax_ready N psrc B {v with pc:=0} hcv0
  have wN : w.indices 0=sampleCount N := by rw [hiw];exact wCount
  have wB : w.indices 5=v.indices 2636 := by rw [hiw];exact wBase
  have wValues : ∀ i : ℕ, i<sampleCount N → NLAPolynomialDegree.readComplex w.memory (v.indices 2636) i=
      p.eval (NLACayleyGridMachine.flatSample (mesh N) radius i) := by simpa only [hmw] using hvalues
  obtain ⟨t3,x,j,he3,hpx,ht3,hj,hxj,hcx,hmax,hmx,hix,hrx⟩:=argmax_call k N psrc B (v.indices 2636) radius p w hpw hcw wN wB wValues
  obtain ⟨f,he4,hh,hpf,hfj,hfR,hfI,hmf,hif,hrf⟩:=selection_call k N psrc B j x hpx hcx hxj
  have hPoint : NLAPolynomialDegree.readComplex x.memory B j=NLACayleyGridMachine.flatSample (mesh N) radius j := by
    rw [hmx,hmw]
    exact hpoints j hj
  obtain ⟨zR,zI⟩:=read_complex_parts x.memory B j _ hPoint
  have hz : (⟨f.registers 4,f.registers 5⟩:ℂ)=NLACayleyGridMachine.flatSample (mesh N) radius j :=
    Complex.ext (hfR.trans zR) (hfI.trans zI)
  refine ⟨6+t1+4+t3+6,f,j,?_,hh,hpf,by omega,hj,hfj,hz,?_,?_,?_,?_⟩
  · rw [execute_add,execute_add,execute_add,execute_add,he0',Option.bind_some,he1,Option.bind_some,he2',Option.bind_some,he3,Option.bind_some]
    exact he4
  · simpa only [hz] using hmax
  · intro z hzOut
    rw [hmf,hmx,hmw]
    exact (hframe z hzOut).trans (congrFun hmu z)
  · intro i hi
    exact (hif i hi).trans ((hix i hi).trans ((hiwHigh i hi).trans ((hiv i hi).trans (hiuHigh i hi))))
  · intro r hr
    exact (hrf r hr).trans ((hrx r (by omega)).trans ((congrFun hrw r).trans ((hrv r (by omega)).trans (congrFun hru r))))

end NLAPhaseMultipointSuffix
