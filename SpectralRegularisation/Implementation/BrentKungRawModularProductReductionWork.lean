module

public import SpectralRegularisation.Implementation.BrentKungRawModularProductCallsWork
public import SpectralRegularisation.Implementation.BrentKungRawModularProductDataWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawModularProductReduction
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
 NLABrentKungRawModularProductProgram NLABrentKungRawModularProductSetup
 NLABrentKungRawModularProductGeometry NLABrentKungRawModularProductData
 NLABrentKungRawModularProductCalls

theorem reduction_prefix (radix stage e NP NQ a b m B N source output : ℕ) (hk : 2≤radix)
 (hb : stage<9) (hbNext : stage+1<9) (args : List Assignment)
 (hArgsBlock : block radix stage=call radix stage (stage+1) (program args))
 (hNodeBlock : block radix (stage+1)=call radix (stage+1) (stage+2)
   (NLAPolynomialRemainderNodeProgram.nodeProgram radix))
 (hOut : ∀ r,24000≤r → ∀ x∈args,r≠destination x)
 (hPBefore : source+2*N≤nodeArena e B) (hMBefore : m+2*(e+1)≤nodeArena e B)
 (hOutputBefore : output+2*e≤nodeArena e B)
 (hEnd : NLAPolynomialRemainderNodeCalls.workspaceEnd radix N (nodeArena e B) e≤productArena radix NP NQ e B)
 (p M : Polynomial ℂ) (hp : p.degree<(N : WithBot ℕ)) (hM : M.Monic) (hDegree : M.natDegree=e)
 (s : MachineState) (hpc : s.pc=address radix stage) (hCache : Cache radix e NP NQ a b m B s)
 (hN : (run args {s with pc := 0}).indices 2300=N)
 (hUq : (run args {s with pc := 0}).indices 2301=e+1)
 (hP : (run args {s with pc := 0}).indices 2302=source)
 (hQ : (run args {s with pc := 0}).indices 2303=m)
 (hW : (run args {s with pc := 0}).indices 2304=nodeArena e B)
 (hCapacity : (run args {s with pc := 0}).indices 2305=e)
 (hOutput : (run args {s with pc := 0}).indices 2306=output)
 (hPWords : ∀ i<N,readComplex s.memory source i=p.coeff i)
 (hMWords : ∀ i<e+1,readComplex s.memory m i=M.coeff i) :
 ∃ ticks ready,execute (rawProductProgram radix) ticks s=some ready ∧ ready.pc=address radix (stage+2) ∧
   Cache radix e NP NQ a b m B ready ∧
   (∀ i<e,readComplex ready.memory output i=(p%M).coeff i) ∧
   (∀ x,(x<output ∨ output+2*e≤x) →
     (x<nodeArena e B ∨ productArena radix NP NQ e B≤x) → ready.memory x=s.memory x) ∧
   (∀ r,24200≤r → ready.indices r=s.indices r) ∧
   (∀ r,32≤r → ready.registers r=s.registers r) ∧
   ticks≤args.length+1+NLAPolynomialRemainderNodeCalls.divisionClock radix N (e+1) e+19*e+50 := by
 let argState := prepared radix stage (stage+1) args s
 have hArgsTrace := setup_execution radix stage (stage+1) args hb hArgsBlock s hpc
 have hArgsMemory : argState.memory=s.memory := prepared_memory _ _ _ _ _
 have hArgsCache : Cache radix e NP NQ a b m B argState :=
   prepared_cache radix stage (stage+1) e NP NQ a b m B args s hCache (fun r hlo _ => hOut r hlo)
 obtain ⟨ticks,ready,hRun,hReadyPc,hWords,hMemory,hIndices,hReals,hClock⟩ :=
   node_trace radix (stage+1) (stage+2) N e source m output (nodeArena e B)
     (productArena radix NP NQ e B) hk hbNext hNodeBlock hPBefore hMBefore hOutputBefore hEnd
     p M hp hM hDegree argState rfl hN hUq hP hQ hW hCapacity hOutput
     (by simpa only [hArgsMemory] using hPWords) (by simpa only [hArgsMemory] using hMWords)
 refine ⟨args.length+1+ticks,ready,?_,hReadyPc,?_,hWords,?_,?_,?_,by omega⟩
 · rw [execute_add,hArgsTrace,Option.bind_some,hRun]
 · exact cache_of_frame _ _ _ _ _ _ _ _ argState ready hArgsCache (fun r hlo _ => hIndices r (by omega))
 · intro x hOutputFrame hArenaFrame
   rw [hMemory x hOutputFrame hArenaFrame,hArgsMemory]
 · intro r hr
   exact (hIndices r (by omega)).trans (prepared_index _ _ _ _ _ _ (hOut r (by omega)))
 · intro r hr
   exact (hReals r hr).trans (congrFun (prepared_registers radix stage (stage+1) args s) r)

end NLABrentKungRawModularProductReduction
