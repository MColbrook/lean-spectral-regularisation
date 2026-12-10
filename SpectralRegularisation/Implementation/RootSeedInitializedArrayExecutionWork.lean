module

public import SpectralRegularisation.Implementation.RootSeedInitializedArrayDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedInitializedMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages

theorem array_runs (s : MachineState) (hL : Layout s) (hpc : s.pc=0) :
    ∃t f, StageRuns arraySources s t f ∧
      t ≤ 30*s.indices 0*s.indices 0+4*s.indices 0+3*chosenBits (s.indices 0)+105 ∧
      ArrayData s f :=by
  let N:=s.indices 0
  let c:=run captureAssignments s
  obtain ⟨heC,hhC⟩:=capture_execute s hpc
  have hc : Cache s c:=capture_cache s
  have h0C : c.indices 0=s.indices 0:=capture_low s 0 (by decide)
  obtain ⟨tp,p,heP,hhP,htP,hP⟩:=
    NLARootSeedPrecisionMachine.precisionProgram_correct {c with pc:=0} rfl
  have hp : Cache s p:=(hc.pc_transfer 0).preserved (fun i hi =>
    hP.indices i (by unfold cacheIndex at hi;omega))
  have hBits : p.indices 18=chosenBits N :=by
    simpa only [chosenBits,h0C] using hP.bits
  have hBudget : 2*(1/2:ℝ)^(chosenBits N) ≤ NLARootSeedProductBudget.seedEpsilon N :=by
    have hq:=hP.precision_budget (by change 0 < c.indices 0;rw [h0C];have hn:=hL.count;omega)
    simpa only [hBits,h0C] using hq
  have hBitBound : chosenBits N ≤ 8+4*N :=by
    have hq:=hP.bit_bound
    simpa only [hBits,h0C] using hq
  let a:=run copyAHAssignments {p with pc:=0}
  obtain ⟨heA,hhA⟩:=copyAH_execute {p with pc:=0} rfl
  have ha : Cache s a:=setters_cache (hp.pc_transfer 0) copyAHAssignments (by simp)
  obtain ⟨h0A,h15A,h16A,hBitsA⟩:=copyAH_values (hp.pc_transfer 0)
  obtain ⟨th,h,heH,hhH,htH,hwH,hmH,hfH⟩:=
    NLARootSeedKrylovMachine.copy_kernel (N*N) (s.indices 15) (s.indices 16)
      (Or.inr hL.ah) {a with pc:=0} rfl h0A h15A h16A
  have hh : Cache s h:=ha.preserved (fun i hi =>
    hfH.indices i (by unfold cacheIndex at hi;omega))
  let d:=run identityUAssignments {h with pc:=0}
  obtain ⟨heD,hhD⟩:=identityU_execute {h with pc:=0} rfl
  have hd : Cache s d:=setters_cache (hh.pc_transfer 0) identityUAssignments (by simp)
  obtain ⟨h0D,h16D⟩:=identityU_values (hh.pc_transfer 0)
  have hd0 : d.indices 0=N:=h0D
  have hd16 : d.indices 16=s.indices 17:=h16D
  obtain ⟨ti,u,heU,hhU,htU,hU,hUMat⟩:=
    identity_fixed N (s.indices 17) {d with pc:=0} rfl hd0 hd16
  have hu : Cache s u:=hd.preserved (fun i hi =>
    hU.indices i (by unfold cacheIndex at hi;omega))
  let e:=run copyUVAssignments {u with pc:=0}
  obtain ⟨heE,hhE⟩:=copyUV_execute {u with pc:=0} rfl
  have he : Cache s e:=setters_cache (hu.pc_transfer 0) copyUVAssignments (by simp)
  obtain ⟨h0E,h15E,h16E⟩:=copyUV_values (hu.pc_transfer 0)
  obtain ⟨tv,v,heV,hhV,htV,hwV,hmV,hfV⟩:=
    NLARootSeedKrylovMachine.copy_kernel (N*N) (s.indices 17) (s.indices 18)
      (Or.inr hL.uv) {e with pc:=0} rfl h0E h15E h16E
  have hv : Cache s v:=he.preserved (fun i hi =>
    hfV.indices i (by unfold cacheIndex at hi;omega))
  have hBitsH : h.indices 61010=chosenBits N:=
    (hfH.indices 61010 (by decide)).trans (hBitsA.trans hBits)
  have hBitsD : d.indices 61010=chosenBits N:=
    (setters_bits identityUAssignments (by simp) {h with pc:=0}).trans hBitsH
  have hBitsU : u.indices 61010=chosenBits N:=
    (hU.indices 61010 (by decide)).trans hBitsD
  have hBitsE : e.indices 61010=chosenBits N:=
    (setters_bits copyUVAssignments (by simp) {u with pc:=0}).trans hBitsU
  have hBitsV : v.indices 61010=chosenBits N:=
    (hfV.indices 61010 (by decide)).trans hBitsE
  have haMem : a.memory=s.memory:=
    (run_memory copyAHAssignments {p with pc:=0}).trans
      (hP.memory.trans (run_memory captureAssignments s))
  have hHMat:=copy_matrix N (s.indices 15) (s.indices 16) {a with pc:=0} h hwH
  change NLARootSeedKrylovWordBridge.matrixWords N (s.indices 16) h.memory=
    NLARootSeedKrylovWordBridge.matrixWords N (s.indices 15) a.memory at hHMat
  rw [haMem] at hHMat
  have hSh : NLARootSeedKrylovMachine.SpanFrame s h (s.indices 16) (N*N) :=by
    intro addr haddr
    exact (hmH addr haddr).trans (congrFun haMem addr)
  have hHu : NLARootSeedKrylovMachine.SpanFrame h u (s.indices 17) (N*N) :=by
    intro addr haddr
    have haddr' : addr < d.indices 16 ∨ d.indices 16+2*(d.indices 0*d.indices 0) ≤ addr :=by
      simpa only [hd0,hd16] using haddr
    exact (hU.outside addr haddr').trans
      (congrFun (run_memory identityUAssignments {h with pc:=0}) addr)
  have hUv : NLARootSeedKrylovMachine.SpanFrame u v (s.indices 18) (N*N) :=by
    intro addr haddr
    exact (hmV addr haddr).trans
      (congrFun (run_memory copyUVAssignments {u with pc:=0}) addr)
  have hVMat:=copy_matrix N (s.indices 17) (s.indices 18) {e with pc:=0} v hwV
  have hVMat' : NLARootSeedKrylovWordBridge.matrixWords N (s.indices 18) v.memory=
      NLARootSeedKrylovWordBridge.matrixWords N (s.indices 17) u.memory :=by
    simpa only [e,run_memory] using hVMat
  obtain ⟨hHFinal,hUFinal,hVFinal⟩:=array_matrices hL hHMat hHu hUMat hUv hVMat'
  have hRaw : ArrayData s v :=by
    constructor
    · exact hv
    · exact hBitsV
    · exact hBudget
    · exact hBitBound
    · exact hHFinal
    · exact hUFinal
    · exact hVFinal
    · exact array_outside hSh hHu hUv
    · intro i hi
      exact (hfV.indices i (by omega)).trans
        ((setters_high copyUVAssignments (by simp) _ i hi).trans
          ((hU.indices i (by omega)).trans
            ((setters_high identityUAssignments (by simp) _ i hi).trans
              ((hfH.indices i (by omega)).trans
                ((setters_high copyAHAssignments (by simp) _ i hi).trans
                  ((hP.indices i (by omega)).trans (capture_high s i hi)))))))
    · intro r hr
      exact (hfV.reals r (by omega)).trans
        ((congrFun (run_reals copyUVAssignments {u with pc:=0}) r).trans
          ((hU.reals r (by omega)).trans
            ((congrFun (run_reals identityUAssignments {h with pc:=0}) r).trans
              ((hfH.reals r (by omega)).trans
                ((congrFun (run_reals copyAHAssignments {p with pc:=0}) r).trans
                  ((congrFun hP.reals r).trans
                    (congrFun (run_reals captureAssignments s) r)))))))
  have hNil : StageRuns [] {v with pc:=0} 0 {v with pc:=0}:=⟨rfl,rfl,rfl⟩
  have h8:=prepend_runs heV hhV hNil
  have h7:=prepend_runs heE hhE h8
  have h6:=prepend_runs heU hhU h7
  have h5:=prepend_runs heD hhD h6
  have h4:=prepend_runs heH hhH h5
  have h3:=prepend_runs heA hhA h4
  have h2:=prepend_runs heP hhP h3
  have h1:=prepend_runs heC hhC h2
  let ticks:=10+1+tp+1+4+1+th+1+2+1+ti+1+3+1+tv+1
  let f:=shiftedFinal arraySources {v with pc:=0}
  have hRuns : StageRuns arraySources s ticks f :=by
    simpa only [arraySources,ticks,f,shiftedFinal,List.foldr_cons,List.foldr_nil,
      Nat.add_assoc,Nat.add_zero] using h1
  have hEnd:=shiftedFinal_fields arraySources {v with pc:=0}
  have htP' : tp ≤ 3*chosenBits N+14 :=by
    simpa only [chosenBits,h0C] using htP
  have htU' : ti ≤ 6*N*N+4*N+32 :=htU
  exact ⟨ticks,f,hRuns,array_clock_bound N (chosenBits N) tp th ti tv htP' htH htU' htV,
    hRaw.transfer hEnd.1 hEnd.2.1 hEnd.2.2⟩

theorem arrayProgram_correct (s : MachineState) (hL : Layout s) (hpc : s.pc=0) :
    ∃t f, execute arrayProgram t s=some f ∧ Halted arrayProgram f ∧
      t ≤ 30*s.indices 0*s.indices 0+4*s.indices 0+3*chosenBits (s.indices 0)+105 ∧
      ArrayData s f :=by
  obtain ⟨t,f,hr,ht,ho⟩:=array_runs s hL hpc
  exact ⟨t,f,stages_execute hr,stages_halted hr,ht,ho⟩

end NLARootSeedInitializedMachine
end
