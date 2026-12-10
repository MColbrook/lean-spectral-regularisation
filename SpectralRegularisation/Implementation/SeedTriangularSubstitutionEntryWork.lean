module

public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionLoopStateWork
public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionInvariantUpdateWork

@[expose] public section

/-! One actual descending substitution step: charged decrement, the complete
ordinary row kernel, and preservation of every previously solved tail. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularSubstitutionEntry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAComplexSelectionMemory
  NLASeedTriangularSubstitutionProgram NLASeedTriangularSubstitutionState
  NLASeedTriangularSubstitutionLoopState NLASeedTriangularSubstitutionInvariant
  NLASeedDescendingVandermondeMemory
open scoped BigOperators

theorem entry_correct (n matrix values basis scratch j i : ℕ) (initial s : MachineState)
    (h : InnerInvariant n matrix values basis scratch j (i+1) initial s)
    (hi : i < j) (hj : j < n)
    (hT : matrix+2*(n*n) ≤ basis) (hV : values+2*n ≤ basis) (hS : basis+2*(n*n) ≤ scratch)
    (hDiv : ∀ r c : Fin n,r < c →
      word initial.memory values c.val-word initial.memory matrix (r.val*n+r.val)≠0) :
    ∃ final,execute substitutionProgram (18*n+88) s=some final ∧
      InnerInvariant n matrix values basis scratch j i initial final := by
  let guarded : MachineState:={s with pc:=address 6}
  let rawDec:=run decrementAssignments {guarded with pc:=0}
  let ready:=callResult 6 7 rawDec
  have heGuard:=guard_execution 5 101090 101101 (address 6) (address 8) (by decide) rfl s h.pc
  simp only [h.zero,h.row,show 0 < i+1 by omega,if_pos] at heGuard
  have hdRaw:=program_correct decrementAssignments {guarded with pc:=0} rfl
  have heDec : execute substitutionProgram 2 guarded=some ready :=
    execute_call 6 7 (program decrementAssignments) (by decide) rfl guarded rawDec rfl 1 hdRaw.1 hdRaw.2.1
  have hdP : Parameters n matrix values basis scratch ready :=
    ((decrement_parameters h.toParameters).pc_transfer 0).call_transfer 6 7
  have hdV:=decrement_values h.toParameters
  have hdRow : ready.indices 101101=i := by
    change (run decrementAssignments {guarded with pc:=0}).indices 101101=i
    have hx : (run decrementAssignments {guarded with pc:=0}).indices 101101=
        (run decrementAssignments s).indices 101101 := rfl
    rw [hx,hdV.1,h.row]
    omega
  have hdCol : ready.indices 101100=j := by
    exact hdV.2.trans h.column
  have hmReady : ready.memory=s.memory := run_memory decrementAssignments {guarded with pc:=0}
  have hReadyFrame : ∀ x,(x < basis ∨ basis+2*(n*n) ≤ x) →
      (x < scratch ∨ scratch+4 ≤ x) → ready.memory x=initial.memory x := by
    simpa only [hmReady] using h.memory
  have hInput (base count t : ℕ) (hb : base+2*count ≤ basis) (ht : t < count) :
      word ready.memory base t=word initial.memory base t :=
    prefix_word n basis scratch initial ready hS hReadyFrame base count t hb ht
  have hiN : i < n := by omega
  let ii : Fin n:=⟨i,hiN⟩
  let jj : Fin n:=⟨j,hj⟩
  have hz : NLASeedTriangularSubstitutionRowDot.divisor ready≠0 := by
    unfold NLASeedTriangularSubstitutionRowDot.divisor
    rw [hdP.values,hdP.matrix,hdP.count,hdRow,hdCol,
      hInput values n j hV hj,hInput matrix (n*n) (i*n+i) hT (flatten_lt n i i hiN hiN)]
    exact hDiv ii jj hi
  have hiReady : ready.indices 101101 < ready.indices 101000 := by rw [hdRow,hdP.count];exact hiN
  have hjReady : ready.indices 101100 < ready.indices 101000 := by rw [hdCol,hdP.count];exact hj
  have hTReady : ready.indices 101001+2*(ready.indices 101000*ready.indices 101000) ≤ ready.indices 101003 := by
    rw [hdP.matrix,hdP.count,hdP.basis];exact hT
  have hVReady : ready.indices 101002+2*ready.indices 101000 ≤ ready.indices 101003 := by
    rw [hdP.values,hdP.count,hdP.basis];exact hV
  have hSReady : ready.indices 101003+2*(ready.indices 101000*ready.indices 101000) ≤ ready.indices 101004 := by
    rw [hdP.basis,hdP.count,hdP.scratch];exact hS
  obtain ⟨raw,heRaw,hhRaw,hpcRaw,hRaw⟩:=
    NLASeedTriangularSubstitutionRow.rowProgram_correct {ready with pc:=0} rfl
      hiReady hjReady hTReady hVReady hSReady hz
  let final:=callResult 7 5 raw
  have heRow : execute substitutionProgram (18*n+85) ready=some final := by
    have he:=execute_call 7 5 NLASeedTriangularSubstitutionRowProgram.rowProgram (by decide) rfl
      ready raw rfl (18*ready.indices 101000+84) heRaw hhRaw
    simpa only [hdP.count,Nat.add_assoc,show 84+1=85 by decide] using he
  have hRow : NLASeedTriangularSubstitutionRow.Result ready final :=
    ⟨⟨hRaw.entry,hRaw.memory⟩,hRaw.indices,hRaw.reals⟩
  have hNewP:=row_parameters hdP hRow
  have hNewCol : final.indices 101100=j := (hRow.indices _ (by
    dsimp [NLASeedTriangularSubstitutionRowSetup.StableIndex];decide)).trans hdCol
  have hNewRow : final.indices 101101=i := (hRow.indices _ (by
    dsimp [NLASeedTriangularSubstitutionRowSetup.StableIndex];decide)).trans hdRow
  have hNewMemory:=row_memory_frame n matrix values basis scratch j i initial ready final hdP hdRow hdCol hiN hj
    hReadyFrame hRow
  have hPoint (r c : Fin n) :
      word final.memory basis (r.val*n+c.val)=
        if r.val*n+c.val=i*n+j then
          NLASeedTriangularSubstitutionMemory.rowDot ready.memory n matrix basis i j/
            NLASeedTriangularSubstitutionRowDot.divisor ready
        else word ready.memory basis (r.val*n+c.val) := by
    simpa only [hdP.basis,hdP.count,hdP.matrix,hdRow,hdCol] using
      hRow.basis_word_update hSReady (r.val*n+c.val) (by rw [hdP.count];exact flatten_lt n r.val c.val r.is_lt c.is_lt)
  have hWords (r c : Fin n) (hne : r≠ii ∨ c≠jj) :
      basisWord n basis final.memory r c=basisWord n basis s.memory r c := by
    have ht : r.val*n+c.val≠i*n+j := by
      rcases hne with hr|hc
      · exact flatten_ne_of_row_ne r c ii jj hr
      · exact flatten_ne_of_column_ne r c ii jj hc
    change word final.memory basis (r.val*n+c.val)=word s.memory basis (r.val*n+c.val)
    rw [hPoint,if_neg ht,hmReady]
  have hZero : ∀ k : Fin (ready.indices 101000),k.val ≤ ready.indices 101101 →
      word ready.memory (ready.indices 101003) (k.val*ready.indices 101000+ready.indices 101100)=0 := by
    rw [hdP.count]
    intro k hk
    rw [hdP.basis,hdCol,hmReady]
    exact h.words.zero k jj rfl (by rw [hdRow] at hk;omega)
  have hRecRaw:=hRow.updated_row_recurrence hSReady hjReady hz hZero
  have hRecAtN :
      NLASeedTriangularSubstitutionRowDot.divisor ready*
        word final.memory (ready.indices 101003) (ready.indices 101101*n+ready.indices 101100)=
      ∑ k : Fin n,if ready.indices 101101 < k.val then
        word ready.memory (ready.indices 101001) (ready.indices 101101*n+k.val)*
          word final.memory (ready.indices 101003) (k.val*n+ready.indices 101100) else 0 := by
    have general (m : ℕ) (hm : ready.indices 101000=m) :
        NLASeedTriangularSubstitutionRowDot.divisor ready*
          word final.memory (ready.indices 101003) (ready.indices 101101*m+ready.indices 101100)=
        ∑ k : Fin m,if ready.indices 101101 < k.val then
          word ready.memory (ready.indices 101001) (ready.indices 101101*m+k.val)*
            word final.memory (ready.indices 101003) (k.val*m+ready.indices 101100) else 0 := by
      cases hm
      exact hRecRaw
    exact general n hdP.count
  have hRecCurrent :
      (word ready.memory values j-word ready.memory matrix (i*n+i))*
        word final.memory basis (i*n+j)=
      ∑ k : Fin n,if i < k.val then word ready.memory matrix (i*n+k.val)*
        word final.memory basis (k.val*n+j) else 0 := by
    simpa only [NLASeedTriangularSubstitutionRowDot.divisor,hdP.values,hdP.matrix,hdP.count,
      hdP.basis,hdRow,hdCol] using hRecAtN
  rw [hInput values n j hV hj,hInput matrix (n*n) (i*n+i) hT (flatten_lt n i i hiN hiN)] at hRecCurrent
  have hRec : recurrence n matrix values basis initial.memory final.memory ii jj := by
    unfold recurrence basisWord
    change (word initial.memory values j-word initial.memory matrix (i*n+i))*
        word final.memory basis (i*n+j)=_
    calc
      _ = ∑ k : Fin n,if i < k.val then word ready.memory matrix (i*n+k.val)*
          word final.memory basis (k.val*n+j) else 0 := hRecCurrent
      _ = _ := by
        change (∑ k : Fin n,if i < k.val then word ready.memory matrix (i*n+k.val)*
          word final.memory basis (k.val*n+j) else 0)=
          ∑ k : Fin n,if i < k.val then word initial.memory matrix (i*n+k.val)*
            word final.memory basis (k.val*n+j) else 0
        apply Finset.sum_congr rfl
        intro k hk
        by_cases hik : i < k.val
        · rw [if_pos hik,if_pos hik,hInput matrix (n*n) (i*n+k.val) hT (flatten_lt n i k.val hiN k.is_lt)]
        · rw [if_neg hik,if_neg hik]
  have hInner:=h.words.update ii jj hi hWords hRec
  have he1:=NLAScalarTrialSelector.execute_trans substitutionProgram 1 2 s guarded ready heGuard heDec
  have heAll:=NLAScalarTrialSelector.execute_trans substitutionProgram _ (18*n+85) s ready final he1 heRow
  refine ⟨final,?_,⟨hNewP,rfl,hNewCol,hNewRow,hInner,hNewMemory⟩⟩
  simpa only [show 1+2+(18*n+85)=18*n+88 by omega] using heAll

end NLASeedTriangularSubstitutionEntry
end
