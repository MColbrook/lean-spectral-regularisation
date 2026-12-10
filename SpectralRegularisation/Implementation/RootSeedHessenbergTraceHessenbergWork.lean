module

public import SpectralRegularisation.Implementation.RootSeedHessenbergOuterExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedHessenbergPair
open DeterministicSpectralRegularisation NLARootSeedHessenbergStep NLARootSeedSparsePair

theorem pair_trace_hessenberg {n k : ℕ} {s f : MachineState} (ht : PairTrace n k s f)
    (hPrefix : hessenbergPrefix (matrixWords s.memory (s.indices 15) n) (s.indices 19))
    (hClear : ∀row c : Fin n, c.val=s.indices 19 → s.indices 19+1<row.val →
      row.val<s.indices 21 → matrixWords s.memory (s.indices 15) n row c=0) :
    hessenbergPrefix (matrixWords f.memory (f.indices 15) n) n := by
  induction k generalizing s f with
  | zero =>
    obtain ⟨rfl,hEnd⟩:=ht
    exact prefix_complete_of_near_end _ _ hPrefix hEnd
  | succ k ih =>
    obtain ⟨u,p,q,col,hr,hp,hq,hcol,hpq,hci,hcj,ho,hRest⟩:=ht
    let z : MachineState:={u with pc:=outerAfterBase}
    let v:=outerControlState z
    have hf:=outer_control_frame z
    have hv:=outer_control_values z
    have hZ0 : z.indices 0=n:=ho.count
    have hZ19 : z.indices 19=s.indices 19:=ho.column
    have hZ21 : z.indices 21=s.indices 21:=ho.second
    have hBase : v.indices 15=s.indices 15 :=
      (hf.2.2 15 (by decide) (by decide) (by decide)).trans ho.hbase
    have hMem : v.memory=u.memory:=hf.1
    have hHV : matrixWords v.memory (v.indices 15) n=matrixWords u.memory (s.indices 15) n := by
      rw [hBase,hMem]
    have h19 : v.indices 19=(if s.indices 21+1<n then s.indices 19 else s.indices 19+1) := by
      simpa only [hZ21,hZ0,hZ19] using hv.1
    have h21 : v.indices 21=(if s.indices 21+1<n then s.indices 21+1 else s.indices 19+3) := by
      simpa only [hZ21,hZ0,hZ19] using hv.2.2.1
    have hpval : p.val=s.indices 19+1:=hp.symm.trans hr.first
    have hqval : q.val=s.indices 21:=hq.symm
    have hPrefix1 : hessenbergPrefix (matrixWords u.memory (s.indices 15) n) (s.indices 19) := by
      rw [ho.hmatrix]
      apply similarity_preserves_prefix p q hpq _ _ _ _ hPrefix
      · omega
      · have h:=hr.target_lower;omega
    have hNewClear : ∀row : Fin n, s.indices 19+1<row.val → row.val<s.indices 21+1 →
        matrixWords u.memory (s.indices 15) n row col=0 := by
      intro row hrow hlt
      by_cases heq : row=q
      · subst row
        exact ho.annihilated
      · have hri : row ≠ p := by intro he;have hv:=congrArg Fin.val he;omega
        have hneq : row.val ≠ s.indices 21 := by
          intro he
          apply heq
          exact Fin.ext (he.trans hq)
        have hOld : row.val<s.indices 21:=by omega
        rw [ho.hmatrix,similarity_other_entry p q hpq _ _ _ row col hri heq hci hcj]
        exact hClear row col hcol.symm hrow hOld
    have hNextPrefix : hessenbergPrefix (matrixWords v.memory (v.indices 15) n) (v.indices 19) := by
      rw [hHV,h19]
      by_cases hkeep : s.indices 21+1<n
      · rw [if_pos hkeep]
        exact hPrefix1
      · rw [if_neg hkeep]
        have hPrefixCol : hessenbergPrefix (matrixWords u.memory (s.indices 15) n) col.val := by
          simpa only [hcol] using hPrefix1
        have hDone := hessenbergPrefix_advance (matrixWords u.memory (s.indices 15) n) col hPrefixCol
          (by
            intro row hrow
            apply hNewClear row
            · simpa only [hcol] using hrow
            · have hlt:=row.isLt
              omega)
        simpa only [hcol] using hDone
    have hNextClear : ∀row c : Fin n, c.val=v.indices 19 → v.indices 19+1<row.val →
        row.val<v.indices 21 → matrixWords v.memory (v.indices 15) n row c=0 := by
      intro row c hc hrow hlt
      rw [hHV]
      by_cases hkeep : s.indices 21+1<n
      · have h19' : v.indices 19=s.indices 19:=by rw [h19,if_pos hkeep]
        have h21' : v.indices 21=s.indices 21+1:=by rw [h21,if_pos hkeep]
        have he : c=col:=Fin.ext (hc.trans (h19'.trans hcol))
        subst c
        exact hNewClear row (by simpa only [h19'] using hrow) (by simpa only [h21'] using hlt)
      · rw [h19,if_neg hkeep] at hrow
        rw [h21,if_neg hkeep] at hlt
        omega
    exact ih hRest hNextPrefix hNextClear

end NLARootSeedHessenbergPair
end
