module
import all TeamC10Framework
import all C10ShortenEight
import all C10Five
import all C10Six
import all C10Seven
import all C10Eight

namespace Erdos556External.TeamC10CloseDetour
open SimpleGraph ActualOddBase Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

theorem budget (s : Fin 38) (lower : 20≤s.val) :
    let d := C10ProfileTables.degree s.val
    s.val+4≤4*d ∧ 6≤d-1 ∧ s.val-1≤3*(d-1)+8 := by
  revert lower s
  decide +kernel

theorem noTenPath {V : Type} [Fintype V] (G : SimpleGraph V)
    (free : ¬(labelled G).HasCycleLength 10)
    (R : Path G.Adj 10) : ¬G.Adj (R.vertex 0) (R.vertex 9) := by
  intro edge
  let e := Fintype.equivFin V
  apply free
  refine ⟨fun t=>e (R.vertex t),e.injective.comp R.injective,?_⟩
  intro i
  have step (a b : Fin 10) (h : G.Adj (R.vertex a) (R.vertex b)) :
      (labelled G).Adj (e (R.vertex a)) (e (R.vertex b)) := by
    change G.Adj (e.symm (e (R.vertex a))) (e.symm (e (R.vertex b)))
    rwa [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  fin_cases i
  · exact step 0 1 (R.step 0)
  · exact step 1 2 (R.step 1)
  · exact step 2 3 (R.step 2)
  · exact step 3 4 (R.step 3)
  · exact step 4 5 (R.step 4)
  · exact step 5 6 (R.step 5)
  · exact step 6 7 (R.step 6)
  · exact step 7 8 (R.step 7)
  · exact step 8 9 (R.step 8)
  exact step 9 0 edge.symm

theorem shorten : TeamC10CloseKernel.Shortener := by
  intro V _ p q G order lower minimum size _ long roof qLong P Q apart link cycleFree i j gap enter leave standard noGrowth _
  obtain ⟨density,stock,short⟩ := budget order lower
  let δ := C10ProfileTables.degree order.val-1
  have ord : Fintype.card V≤3*δ+8 := by rw [size]; exact short
  have margin : Fintype.card V+1≤4*δ := by dsimp [δ]; omega
  obtain ⟨u,lo,hi,U,uFirst,uLast,clean⟩ :=
    C10ShortenEight.shorten_with_reserve G minimum margin (noTenPath G cycleFree) stock long roof
      P Q qLong apart standard noGrowth i j gap enter leave
  let allowed : V → Prop := fun v=>∀i,P.vertex i≠v
  have inhabit : ∃ k,(shortFact% Erdos556External.ShortOutsidePath.Eligible) G.Adj allowed
      (Q.vertex 0) (Q.vertex (Fin.last q)) k := ⟨u,lo,U,uFirst,uLast,fun b a=>clean a b⟩
  obtain ⟨r,⟨rLo,R,first,last,inside⟩,minimal⟩ :=
    (shortFact% Erdos556External.ShortOutsidePath.recruit_minimum) inhabit
  have rHi : r≤8 := by
    by_contra tooLarge
    exact minimal u (by omega) ⟨lo,U,uFirst,uLast,fun b a=>clean a b⟩
  have fresh : ∀ a b,P.vertex a≠R.vertex b := fun a b=>inside b a
  have h1 : G.Adj (P.vertex i) (R.vertex 0) := by rw [show R.vertex 0=Q.vertex 0 from first];exact enter
  have h2 : G.Adj (R.vertex (Fin.last r)) (P.vertex j) := by
    rw [show R.vertex (Fin.last r)=Q.vertex (Fin.last q) from last];exact leave
  have deny (s : Nat) (sl : 3≤s) (sh : s<r) (T : Path G.Adj (s+1))
      (start : T.vertex 0=R.vertex 0) (finish : T.vertex (Fin.last s)=R.vertex (Fin.last r))
      (support : ∀ a b,P.vertex a≠T.vertex b) : False :=
    minimal s sh ⟨sl,T,start.trans first,finish.trans last,fun b a=>support a b⟩
  by_cases small : r≤4
  · exact ⟨r,rLo,by omega,R,first,last,fresh⟩
  by_cases low : p+r≤11
  · exact (noGrowth (C16Splice.insert G P R fresh i j (by omega) (by omega) (by omega) h1 h2)).elim
  exfalso
  rcases (show r=5 ∨ r=6 ∨ r=7 ∨ r=8 by omega) with rfl|rfl|rfl|rfl
  · have full : p=7 := by omega
    subst p
    exact C10Five.impossible G minimum P R fresh noGrowth i j gap h1 h2 cycleFree link margin
  · apply C10Six.impossible G minimum P R fresh link cycleFree noGrowth i j gap h1 h2
      (by omega) roof stock (by omega) margin
    rintro ⟨s,sl,sh,T,start,finish,support⟩
    exact deny s sl (by omega) T start finish support
  · obtain ⟨s,sl,sh,T,start,finish,support⟩ :=
      C10Seven.shorten G minimum P R fresh noGrowth i j gap h1 h2 (by omega) roof ord margin stock
    exact deny s sl (by omega) T start finish support
  · exact C10Eight.impossible G minimum P R fresh noGrowth i j gap h1 h2 cycleFree link margin long roof
      (fun s sl sh=>deny s sl (by omega))

#print axioms shorten
end Erdos556External.TeamC10CloseDetour
