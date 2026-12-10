module

public import SpectralRegularisation.Implementation.RootSeedKrylovLayoutWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedKrylovMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages

structure BodyOutput (initial s f : MachineState) (j : ℕ) : Prop where
  cache : Cache initial f
  counter : f.indices 60006=j+1
  row : ∀i < initial.indices 0,
    NLAPolynomialDegree.readComplex f.memory (initial.indices 17) (initial.indices 0*j+i)=
      NLAPolynomialDegree.readComplex s.memory (initial.indices 18) i
  current : ∀i < initial.indices 0,
    NLAPolynomialDegree.readComplex f.memory (initial.indices 18) i=
      NLAOrdinaryRectangularProductWords.entryValue s.memory 1 (initial.indices 0)
        (initial.indices 15) (initial.indices 18) i 0
  outside : ∀addr,
    (addr < initial.indices 17+2*(initial.indices 0*j) ∨
      initial.indices 17+2*(initial.indices 0*j)+2*initial.indices 0 ≤ addr) →
    (addr < initial.indices 18 ∨ initial.indices 18+2*initial.indices 0 ≤ addr) →
    (addr < initial.indices 19 ∨ initial.indices 19+2*initial.indices 0 ≤ addr) →
    f.memory addr=s.memory addr
  indices : ∀i, 60100 ≤ i → f.indices i=s.indices i
  reals : ∀r, 10 ≤ r → f.registers r=s.registers r

theorem body_clock_bound (N tc tx : ℕ) (hc : tc ≤ 12*N+16) (hx : tx ≤ 12*N+16) :
    6+1+tc+1+5+1+NLAOrdinaryRectangularProductProgram.clock 1 N+1+3+1+tx+1+1+1+0 ≤
      18*N*N+56*N+73 := by
  calc
    _≤6+1+(12*N+16)+1+5+1+NLAOrdinaryRectangularProductProgram.clock 1 N+1+3+1+(12*N+16)+1+1+1+0 := by omega
    _=_ := by simp only [NLAOrdinaryRectangularProductProgram.clock];ring

theorem body_runs (initial s : MachineState) (hL : Layout initial) (hc : Cache initial s)
    (j : ℕ) (hj : s.indices 60006=j) (hjn : j < initial.indices 0) (hpc : s.pc=0) :
    ∃t f, StageRuns bodySources s t f ∧ t ≤ 18*initial.indices 0*initial.indices 0+56*initial.indices 0+73 ∧
      BodyOutput initial s f j := by
  let N:=initial.indices 0
  let H:=initial.indices 15
  let W:=initial.indices 17
  let X:=initial.indices 18
  let Y:=initial.indices 19
  let T:=W+2*(N*j)
  have hTX : T+2*N ≤ X:=hL.row_end j hjn
  have hHT : H+2*(N*N) ≤ T:=by
    have hh:=hL.h_before_w
    dsimp [H,N,T,W]
    omega
  let a:=run rowAssignments s
  obtain ⟨heA,hhA,hpcA⟩:=row_execute s hpc
  obtain ⟨h0A,h15A,h16A⟩:=row_values hc j hj
  have hcA : Cache initial a:=setters_cache hc rowAssignments (by simp)
  obtain ⟨tc,c,heC,hhC,htC,hwC,hmC,hfC⟩:=copy_kernel N X T (Or.inl hTX)
    {a with pc:=0} rfl h0A h15A h16A
  have hcC : Cache initial c:=(hcA.pc_transfer 0).kernel hfC
  let b:=run productAssignments {c with pc:=0}
  obtain ⟨heB,hhB,hpcB⟩:=product_execute {c with pc:=0} rfl
  obtain ⟨h47000,h47001,h47002,h47003,h47004⟩:=product_values (hcC.pc_transfer 0)
  have hcB : Cache initial b:=setters_cache (hcC.pc_transfer 0) productAssignments (by simp)
  obtain ⟨d,heD,hhD,hwD,hmD,hfD⟩:=product_kernel N H X Y hL.product_sep hL.xy
    {b with pc:=0} rfl h47000 h47001 h47002 h47003 h47004
  have hcD : Cache initial d:=(hcB.pc_transfer 0).kernel hfD
  let e:=run downAssignments {d with pc:=0}
  obtain ⟨heE,hhE,hpcE⟩:=down_execute {d with pc:=0} rfl
  obtain ⟨h0E,h15E,h16E⟩:=down_values (hcD.pc_transfer 0)
  have hcE : Cache initial e:=setters_cache (hcD.pc_transfer 0) downAssignments (by simp)
  obtain ⟨tx,x,heX,hhX,htX,hwX,hmX,hfX⟩:=copy_kernel N Y X (Or.inl hL.xy)
    {e with pc:=0} rfl h0E h15E h16E
  have hcX : Cache initial x:=(hcE.pc_transfer 0).kernel hfX
  let o:=run advanceAssignments {x with pc:=0}
  obtain ⟨heO,hhO,hpcO⟩:=advance_execute {x with pc:=0} rfl
  have hcO : Cache initial o:=setters_cache (hcX.pc_transfer 0) advanceAssignments (by simp)
  have hNil : StageRuns [] {o with pc:=0} 0 {o with pc:=0}:=⟨rfl,rfl,rfl⟩
  have h7:=prepend_runs heO hhO hNil
  have h6:=prepend_runs heX hhX h7
  have h5:=prepend_runs heE hhE h6
  have h4:=prepend_runs heD hhD h5
  have h3:=prepend_runs heB hhB h4
  have h2:=prepend_runs heC hhC h3
  have h1:=prepend_runs heA hhA h2
  let ticks:=6+1+tc+1+5+1+NLAOrdinaryRectangularProductProgram.clock 1 N+1+3+1+tx+1+1+1+0
  let f:=shiftedFinal bodySources {o with pc:=0}
  have hRuns : StageRuns bodySources s ticks f:=by
    convert h1 using 1 <;> dsimp [bodySources,ticks,f,shiftedFinal] <;> ring
  have hEnd:=shiftedFinal_fields bodySources {o with pc:=0}
  have hMem : f.memory=x.memory :=hEnd.1.trans (run_memory _ _)
  have hciA : a.indices 60006=s.indices 60006:=setters_counter rowAssignments (by simp) s
  have hciC : c.indices 60006=j:=(hfC.indices _ (by omega)).trans (hciA.trans hj)
  have hciB : b.indices 60006=j:=(setters_counter productAssignments (by simp) _).trans hciC
  have hciD : d.indices 60006=j:=(hfD.indices _ (by omega)).trans hciB
  have hciE : e.indices 60006=j:=(setters_counter downAssignments (by simp) _).trans hciD
  have hciX : x.indices 60006=j:=(hfX.indices _ (by omega)).trans hciE
  have hInputX (i : ℕ) (hi : i < N) :
      NLAPolynomialDegree.readComplex b.memory X i=NLAPolynomialDegree.readComplex s.memory X i := by
    simpa only [b,a,run_memory] using span_read {a with pc:=0} c T N X N hmC (Or.inr hTX) i hi
  have hInputH (i : ℕ) (hi : i < N*N) :
      NLAPolynomialDegree.readComplex b.memory H i=NLAPolynomialDegree.readComplex s.memory H i := by
    simpa only [b,a,run_memory] using span_read {a with pc:=0} c T N H (N*N) hmC (Or.inl hHT) i hi
  have hEntry (i : ℕ) (hi : i < N) :
      NLAOrdinaryRectangularProductWords.entryValue b.memory 1 N H X i 0=
      NLAOrdinaryRectangularProductWords.entryValue s.memory 1 N H X i 0 := by
    unfold NLAOrdinaryRectangularProductWords.entryValue
    apply Finset.sum_congr rfl
    intro k hk
    have hkN:=Finset.mem_range.mp hk
    simp only [Nat.mul_one,Nat.add_zero,hInputH _ (flat_index_lt N i k hi hkN),hInputX k hkN]
  refine ⟨ticks,f,hRuns,?_,?_⟩
  · exact body_clock_bound N tc tx htC htX
  · constructor
    · exact hcO.preserved (fun i _ => congrFun hEnd.2.2 i)
    · exact (congrFun hEnd.2.2 60006).trans
        ((advance_value (hcX.pc_transfer 0)).trans (congrArg (fun v => v+1) hciX))
    · intro i hi
      have htWY : T+2*N ≤ Y :=by have hy:=hL.xy;omega
      have hBeforeD:=span_read {b with pc:=0} d Y N T N hmD (Or.inl htWY) i hi
      have hBeforeX:=span_read {e with pc:=0} x X N T N hmX (Or.inl hTX) i hi
      have hflat : W+2*(N*j+i)=T+2*i:=by dsimp [T];ring
      have hread : NLAPolynomialDegree.readComplex f.memory W (N*j+i)=
          NLAPolynomialDegree.readComplex x.memory T i :=by
        rw [hMem]
        simp only [NLAPolynomialDegree.readComplex,hflat]
      exact hread.trans (hBeforeX.trans (by
        simpa only [e,b,a,run_memory] using hBeforeD.trans (hwC i hi)))
    · intro i hi
      rw [hMem]
      exact (hwX i hi).trans (by simpa only [e,run_memory] using (hwD i hi).trans (hEntry i hi))
    · intro addr hT hX hY
      exact (congrFun hMem addr).trans ((hmX addr hX).trans (by
        simpa only [e,b,a,run_memory] using (hmD addr hY).trans (hmC addr hT)))
    · intro i hi
      exact (congrFun hEnd.2.2 i).trans ((setters_high advanceAssignments (by simp) _ i hi).trans
        ((hfX.indices i (by omega)).trans ((setters_high downAssignments (by simp) _ i hi).trans
          ((hfD.indices i (by omega)).trans ((setters_high productAssignments (by simp) _ i hi).trans
            ((hfC.indices i (by omega)).trans (setters_high rowAssignments (by simp) s i hi)))))))
    · intro r hr
      exact (congrFun hEnd.2.1 r).trans ((congrFun (run_reals advanceAssignments {x with pc:=0}) r).trans
        ((hfX.reals r hr).trans ((congrFun (run_reals downAssignments {d with pc:=0}) r).trans
          ((hfD.reals r hr).trans ((congrFun (run_reals productAssignments {c with pc:=0}) r).trans
            ((hfC.reals r hr).trans (congrFun (run_reals rowAssignments s) r)))))))

end NLARootSeedKrylovMachine
end
