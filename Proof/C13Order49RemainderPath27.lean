module
public meta import Lean.PrivateName
import all C13LateTerminalPath
import all C13Order48PruneVertex

/-! The equality line at 260 edges on shores 19 and 20 still
contains a 27-vertex path. Erasing a low-degree vertex contradicts
the available even-path bound on two shores of size 19. -/
namespace Erdos556External.C13Order49RemainderPath27

open RamseyC12 Erdos556.OddWindows
open SimpleGraph
open C12ShortCircumference (relation edge_count)
open C13BipartiteDefects (side oriented sideList)
open C13BipartiteThreePath (neighbors neighbors_spec neighbors_card)
open BipartiteComponentBudget (bound)
open BipartiteGRSReduction (Bound population from_degree_steps)
open BipartiteVertexDeletion (erase restricted count_edges count_side no_path)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowCap%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))
macro "pathSide%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13LateTerminalPath name.getId))

private def initialSegment {V : Type*} {H : V→V→Prop} {n : Nat} (P : Path H (n+1)) :
    Path H n := by
  let pos (i : Fin n) : Fin (n+1) := i.castSucc
  refine ⟨P.vertex ∘ pos,P.injective.comp (Fin.castSucc_injective n),?_⟩
  intro i
  exact P.step ⟨i.val,by have h:=i.isLt;omega⟩

private def append {V : Type*} {H : V→V→Prop} (P : Path H 26) (x : V)
    (fresh : x∉Set.range P.vertex) (edge : H (P.vertex 25) x) : Path H 27 := by
  let seq (i : Fin 27) := if h : i.val<26 then P.vertex ⟨i.val,h⟩ else x
  refine ⟨seq,?_,?_⟩
  · intro i j same
    by_cases hi : i.val<26 <;> by_cases hj : j.val<26
    · rw [show seq i=P.vertex ⟨i.val,hi⟩ by simp [seq,hi],
          show seq j=P.vertex ⟨j.val,hj⟩ by simp [seq,hj]] at same
      exact Fin.ext (congrArg (fun r : Fin 26=>r.val) (P.injective same))
    · exact (fresh ⟨⟨i.val,hi⟩,by simpa [seq,hi,hj] using same⟩).elim
    · exact (fresh ⟨⟨j.val,hj⟩,by simpa [seq,hi,hj] using same.symm⟩).elim
    apply Fin.ext
    have := i.isLt
    have := j.isLt
    omega
  intro i
  by_cases last : i.val=25
  · have h : i=25 := Fin.ext last
    subst i
    exact edge
  have inner : i.val+1<26 := by have := i.isLt;omega
  change H (seq ⟨i.val,by have := i.isLt;omega⟩) (seq ⟨i.val+1,by have := i.isLt;omega⟩)
  simp only [seq,dite_eq_left (show i.val<26 by have := i.isLt;omega),dite_eq_left inner]
  exact P.step ⟨i.val,by omega⟩

private def rev {V : Type*} {H : V→V→Prop} (P : Path H 26)
    (symm : ∀ {x y},H x y→H y x) : Path H 26 := by
  let index (i : Fin 26) : Fin 26 := ⟨25-i.val,by omega⟩
  refine ⟨P.vertex ∘ index,P.injective.comp ?_,?_⟩
  · intro i j eq
    have h := congrArg Fin.val eq
    change 25-i.val=25-j.val at h
    apply Fin.ext
    have := i.isLt
    have := j.isLt
    omega
  intro i
  let atPos : Fin 25 := ⟨24-i.val,by omega⟩
  have h := symm (P.step atPos)
  change H (P.vertex ⟨25-i.val,by omega⟩) (P.vertex ⟨25-(i.val+1),by omega⟩)
  have first : (⟨25-i.val,by omega⟩ : Fin 26)=⟨atPos.val+1,by have := atPos.isLt;omega⟩ :=
    Fin.ext (by dsimp [atPos];have := i.isLt;omega)
  have last : (⟨25-(i.val+1),by omega⟩ : Fin 26)=⟨atPos.val,by have := atPos.isLt;omega⟩ :=
    Fin.ext (by dsimp [atPos];omega)
  rwa [first,last]

private theorem even_path_absent {V : Type*} {H : V→V→Prop}
    (no : ¬Nonempty (Path H 27)) : ¬Nonempty (Path H 28) :=
  fun ⟨P⟩=>no ⟨initialSegment P⟩

private theorem min_larger {m : Nat} (G : Graph m) (part : Fin m→Bool) (c : Bool)
    (proper : ∀ x y,(relation G).Adj x y→part x≠part y)
    (small : (side part c).card=19) (large : (side part (!c)).card=20)
    (mass : G.edgeCount=260) (absent : ¬Nonempty (Path (relation G).Adj 27))
    (w : Fin m) (hw : w∈side part (!c)) : 13≤(neighbors (relation G) part (!c) w).card := by
  classical
  let H := C13LateTerminalPath.actual G
  let K := erase H w
  let shades := @restricted (Fin m) w part
  have properK : ∀ x y,K.Adj x y→shades x≠shades y := fun x y h=>proper x.val y.val h
  have none : ¬Nonempty (Path K.Adj 28) := no_path (even_path_absent absent) w
  have cap := from_degree_steps (by decide : 0<13)
    (BipartiteJacksonConsumer.unbalanced_step (by decide) BipartiteJacksonCovering.covering_cycles)
    (BipartiteBalancedGRSFinal.balanced_step 13) K shades properK none
  have wShade := (C13BipartiteDefects.member part (!c) w).mp hw
  have lhs := count_side part c w
  have rhs := count_side part (!c) w
  change population shades c+(if part w=c then 1 else 0)=population part c at lhs
  change population shades (!c)+(if part w= !c then 1 else 0)=population part (!c) at rhs
  rw [(pathSide% Erdos556External.C13LateTerminalPath.exact_side),small] at lhs
  rw [(pathSide% Erdos556External.C13LateTerminalPath.exact_side),large] at rhs
  have a : population shades c=19 := by
    have ne : part w≠c := by rw [wShade];cases c <;> decide
    rw [ite_eq_right ne] at lhs
    omega
  have b : population shades (!c)=19 := by rw [ite_eq_left wShade] at rhs;omega
  have pop : ∀ k,population shades k=19 := by cases c <;> intro k <;> cases k <;> first | exact a | exact b
  have limit : K.edgeFinset.card≤247 := by
    unfold Bound at cap
    rw [pop false,pop true] at cap
    have n : bound (13 : ℚ) (min 19 19) (max 19 19)=247 := by decide +kernel
    change (K.edgeFinset.card : ℚ)≤bound 13 (min 19 19) (max 19 19) at cap
    rw [n] at cap
    exact_mod_cast cap
  have edgeSplit := count_edges H w
  have eH : H.edgeFinset.card=260 := (C13LateTerminalPath.edge_exact G).trans mass
  rw [eH] at edgeSplit
  change K.edgeFinset.card+H.degree w=260 at edgeSplit
  have same : H.neighborFinset w=neighbors (relation G) part (!c) w := by
    ext z
    rw [SimpleGraph.mem_neighborFinset,neighbors_spec]
    constructor
    · intro edge
      refine ⟨(C13BipartiteDefects.member part _ _).mpr ?_,edge⟩
      rw [Bool.not_not]
      have ne := proper w z edge
      rw [wShade] at ne
      cases c <;> cases hz : part z <;> simp_all
    exact And.right
  rw [←same,SimpleGraph.card_neighborFinset_eq_degree]
  omega

private theorem exact_larger {m : Nat} (G : Graph m) (part : Fin m→Bool) (c : Bool)
    (proper : ∀ x y,(relation G).Adj x y→part x≠part y)
    (small : (side part c).card=19) (large : (side part (!c)).card=20)
    (mass : G.edgeCount=260) (absent : ¬Nonempty (Path (relation G).Adj 27))
    (w : Fin m) (hw : w∈side part (!c)) : (neighbors (relation G) part (!c) w).card=13 := by
  classical
  let T := side part (!c)
  let H := relation G
  let N := neighbors H part (!c)
  have row (x : Fin m) : (N x).card+(C13BipartiteDefects.defects H part (!c) x).card=19 := by
    rw [show (N x).card=H.degreeIn (sideList part (!!c)) x from neighbors_card H part (!c) x]
    have eq := (rowCap% Erdos556External.C13BipartiteDefects.row_total) H part (!c) x
    rw [Bool.not_not,small] at eq
    simpa only [Bool.not_not] using eq
  have hE : H.edgeCount=260 := (edge_count G).trans mass
  have tot := oriented H part proper (!c)
  rw [hE,Bool.not_not,small,large] at tot
  have sums := Finset.sum_congr (s₁:=T) rfl (fun x _=>row x)
  rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul] at sums
  change (∑ x∈T,(N x).card)+(∑ x∈T,(C13BipartiteDefects.defects H part (!c) x).card)=T.card*19 at sums
  have size : T.card=20 := large
  change 260+(∑ x∈T,(C13BipartiteDefects.defects H part (!c) x).card)=380 at tot
  have aTotal : (∑ x∈T,(N x).card)=260 := by omega
  have low := min_larger G part c proper small large mass absent w hw
  change 13≤(N w).card at low
  have balance := Finset.sum_erase_add T (fun x=>(N x).card) hw
  have rest := Finset.sum_le_sum (s:=T.erase w) (fun x hx=>min_larger G part c proper small large mass
    absent x (Finset.mem_erase.mp hx).2)
  have n19 : (T.erase w).card=19 := by rw [Finset.card_erase_of_mem hw]; exact congrArg (·-1) large
  rw [Finset.sum_const,Nat.nsmul_eq_mul,n19] at rest
  change 19*13≤∑ x∈T.erase w,(N x).card at rest
  change (N w).card=13
  omega


private def placeA (i : Fin 13) : Fin 26 := ⟨2*i.val,by have := i.isLt;omega⟩
private def placeB (i : Fin 13) : Fin 26 := ⟨2*i.val+1,by have := i.isLt;omega⟩

private theorem placeA_injective : Function.Injective placeA := by decide +kernel
private theorem placeB_injective : Function.Injective placeB := by decide +kernel

private theorem at_place (i : Fin 26) :
    (i.val%2=0 ∧ ∃ j,placeA j=i) ∨ (i.val%2=1 ∧ ∃ j,placeB j=i) :=
  (by decide +kernel : ∀ i : Fin 26,
    (i.val%2=0 ∧ ∃ j,placeA j=i) ∨ (i.val%2=1 ∧ ∃ j,placeB j=i)) i

private def shiftEnd {V : Type*} {H : V→V→Prop}
    (symm : ∀ {x y},H x y→H y x) (P : Path H 26) (j : Fin 13)
    (edge : H (P.vertex (placeA j)) (P.vertex 25)) : Path H 26 := by
  let t := 2*j.val
  let move (i : Fin 26) : Fin 26 := ⟨if i.val≤t then i.val else 26+t-i.val,by
    have hi := i.isLt;split <;> omega⟩
  have twice (i : Fin 26) : move (move i)=i := by
    apply Fin.ext
    change (if (if i.val≤t then i.val else 26+t-i.val)≤t then
      (if i.val≤t then i.val else 26+t-i.val) else 26+t-(if i.val≤t then i.val else 26+t-i.val))=i.val
    by_cases hi : i.val≤t
    · simp [hi]
    have cap := i.isLt
    have next : ¬26+t-i.val≤t := by omega
    rw [ite_eq_right hi,ite_eq_right next]
    omega
  refine ⟨P.vertex ∘ move,P.injective.comp (fun a b eq=>(twice a).symm.trans ((congrArg move eq).trans (twice b))),?_⟩
  intro i
  have fit := i.isLt
  change H (P.vertex (move ⟨i.val,by omega⟩)) (P.vertex (move ⟨i.val+1,by omega⟩))
  rcases lt_trichotomy i.val t with small|equal|large
  · have e₁ : move ⟨i.val,by omega⟩=⟨i.val,by omega⟩ := Fin.ext (by change (if i.val≤t then i.val else _)=i.val; simp [small.le])
    have e₂ : move ⟨i.val+1,by omega⟩=⟨i.val+1,by omega⟩ := Fin.ext (by change (if i.val+1≤t then i.val+1 else _)=i.val+1; simp [small])
    rw [e₁,e₂]
    exact P.step i
  · have left : move ⟨i.val,by omega⟩=placeA j := Fin.ext (by
      change (if i.val≤t then i.val else _)=t
      rw [ite_eq_left equal.le,equal])
    have right : move ⟨i.val+1,by omega⟩=(25 : Fin 26) := Fin.ext (by
      change (if i.val+1≤t then i.val+1 else 26+t-(i.val+1))=25
      rw [ite_eq_right (by omega)]
      omega)
    rwa [left,right]
  let s : Fin 25 := ⟨25+t-i.val,by omega⟩
  have left : move ⟨i.val,by omega⟩=⟨s.val+1,by have := s.isLt;omega⟩ := Fin.ext (by
    change (if i.val≤t then i.val else 26+t-i.val)=s.val+1
    rw [ite_eq_right (by omega)]
    dsimp [s]
    omega)
  have right : move ⟨i.val+1,by omega⟩=⟨s.val,by have := s.isLt;omega⟩ := Fin.ext (by
    change (if i.val+1≤t then i.val+1 else 26+t-(i.val+1))=s.val
    rw [ite_eq_right (by omega)]
    dsimp [s]
    omega)
  rw [left,right]
  exact symm (P.step s)

private theorem shiftedLast {V : Type*} {H : V→V→Prop}
    (symm : ∀ {x y},H x y→H y x) (P : Path H 26) (j : Fin 13)
    (edge : H (P.vertex (placeA j)) (P.vertex 25)) :
    (shiftEnd symm P j edge).vertex 25=P.vertex (placeB j) := by
  apply congrArg P.vertex
  apply Fin.ext
  change (if 25≤2*j.val then 25 else 26+2*j.val-25)=2*j.val+1
  have := j.isLt
  rw [ite_eq_right (by omega)]
  omega

private theorem shiftedRange {V : Type*} {H : V→V→Prop}
    (symm : ∀ {x y},H x y→H y x) (P : Path H 26) (j : Fin 13)
    (edge : H (P.vertex (placeA j)) (P.vertex 25)) :
    Set.range (shiftEnd symm P j edge).vertex⊆Set.range P.vertex := by
  rintro z ⟨i,rfl⟩
  exact ⟨_,rfl⟩

private theorem shade_after {m : Nat} (G : Graph m) (part : Fin m→Bool)
    (proper : ∀ x y,(relation G).Adj x y→part x≠part y)
    (P : Path (relation G).Adj 26) (i : Fin 26) :
    part (P.vertex i)=if i.val%2=0 then part (P.vertex 0) else !(part (P.vertex 0)) := by
  have walk : ∀ k : Nat,∀ hk : k<26,
      part (P.vertex ⟨k,hk⟩)=if k%2=0 then part (P.vertex 0) else !(part (P.vertex 0)) := by
    intro k
    induction k with
    | zero => intro _;rfl
    | succ k ih =>
      intro hk
      have near := ih (by omega : k<26)
      have edge := P.step ⟨k,by omega⟩
      have differs := proper _ _ edge
      change part (P.vertex ⟨k,by omega⟩)≠part (P.vertex ⟨k+1,by omega⟩) at differs
      have flip : ∀ a b : Bool,a≠b→b= !a := by decide +kernel
      have follow := flip _ _ differs
      rw [near] at follow
      change part (P.vertex ⟨k+1,hk⟩)=_
      rw [follow]
      by_cases parity : k%2=0
      · rw [ite_eq_left parity,ite_eq_right (by omega)]
      rw [ite_eq_right parity,ite_eq_left (by omega),Bool.not_not]
  exact walk i.val i.isLt

theorem recruit {m : Nat} (G : Graph m) (part : Fin m→Bool) (c : Bool)
    (proper : ∀ x y,(relation G).Adj x y→part x≠part y)
    (small : (side part c).card=19) (large : (side part (!c)).card=20)
    (mass : G.edgeCount=260) : Nonempty (Path (relation G).Adj 27) := by
  classical
  by_contra absent
  let H := relation G
  have price : BipartiteComponentBudget.bound (12 : ℚ) ((side part c).card : ℚ)
        ((side part (!c)).card : ℚ)<G.edgeCount := by
    rw [small,large,mass]
    decide +kernel
  obtain ⟨walk⟩ := C13LateTerminalPath.recruit G part c proper (by omega) 12 (by decide) price
  obtain ⟨P,first⟩ : ∃ P : Path H.Adj 26,part (P.vertex 0)=c := by
    by_cases starts : part (walk.vertex 0)=c
    · exact ⟨walk,starts⟩
    let P := rev walk @H.symmetric
    refine ⟨P,?_⟩
    change part (walk.vertex 25)=c
    have last := shade_after G part proper walk (25 : Fin 26)
    change part (walk.vertex 25)= !(part (walk.vertex 0)) at last
    rw [last]
    cases c <;> cases val : part (walk.vertex 0) <;> simp_all
  let a : Fin 13 ↪ Fin m := ⟨P.vertex ∘ placeA,P.injective.comp placeA_injective⟩
  let b : Fin 13 ↪ Fin m := ⟨P.vertex ∘ placeB,P.injective.comp placeB_injective⟩
  let A := Finset.univ.map a
  let B := Finset.univ.map b
  have ca : A.card=13 := by simp [A]
  have cb : B.card=13 := by simp [B]
  have a_part (i : Fin 13) : part (a i)=c := by
    have h := shade_after G part proper P (placeA i)
    have even : (placeA i).val%2=0 := by change (2*i.val)%2=0;omega
    rw [ite_eq_left even,first] at h
    exact h
  have b_part (i : Fin 13) : part (b i)= !c := by
    have h := shade_after G part proper P (placeB i)
    have odd : (placeB i).val%2≠0 := by change (2*i.val+1)%2≠0;omega
    rw [ite_eq_right odd,first] at h
    exact h
  have inA (x : Fin m) (hx : x∈A) : part x=c := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact a_part i
  have inB (x : Fin m) (hx : x∈B) : part x= !c := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact b_part i
  have complete (R : Path H.Adj 26) (same : Set.range R.vertex⊆Set.range P.vertex)
      (atB : part (R.vertex 25)= !c) :
      neighbors H part (!c) (R.vertex 25)=A := by
    have size := exact_larger G part c proper small large mass absent (R.vertex 25)
      ((C13BipartiteDefects.member part (!c) _).mpr atB)
    apply Finset.eq_of_subset_of_card_le _ (by rw [ca,size])
    intro x hx
    obtain ⟨sideX,edge⟩ := neighbors_spec.mp hx
    have cross := (C13BipartiteDefects.member part (!!c) x).mp sideX
    rw [Bool.not_not] at cross
    by_contra missing
    have fresh : x∉Set.range R.vertex := by
      intro hits
      obtain ⟨i,rfl⟩ := same hits
      rcases at_place i with ⟨_,j,rfl⟩|⟨_,j,rfl⟩
      · exact missing (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
      have unequal : c≠ !c := by cases c <;> decide
      exact unequal (cross.symm.trans (b_part j))
    exact absent ⟨append R x fresh edge⟩
  have atLast : part (P.vertex 25)= !c := b_part 12
  have allLast := complete P (fun _ h=>h) atLast
  have pair (i j : Fin 13) : H.Adj (a i) (b j) := by
    have near : a j∈A := Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
    have edge := H.symmetric ((neighbors_spec.mp (allLast.symm ▸ near)).2)
    let R := shiftEnd @H.symmetric P j edge
    have eq : R.vertex 25=b j := shiftedLast @H.symmetric P j edge
    have pay := complete R (shiftedRange @H.symmetric P j edge) (eq.symm ▸ b_part j)
    rw [eq] at pay
    have atA : a i∈A := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
    exact H.symmetric ((neighbors_spec.mp (pay.symm ▸ atA)).2)
  let T := (side part (!c))\B
  have sub : B⊆side part (!c) := fun v h=>(C13BipartiteDefects.member part (!c) _).mpr (inB v h)
  have cards := Finset.card_sdiff_of_subset sub
  change T.card=(side part (!c)).card-B.card at cards
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (by omega : 0<T.card)
  obtain ⟨onB,yOut⟩ := Finset.mem_sdiff.mp hy
  let N := neighbors H part (!c) y
  have nSize : N.card=13 := exact_larger G part c proper small large mass absent y onB
  have nearby : ∃ x∈A,x∈N := by
    by_contra! sep
    have dis : Disjoint A N := Finset.disjoint_left.mpr sep
    have union : A∪N⊆side part c := by
      intro x hx
      rcases Finset.mem_union.mp hx with ha|hn
      · exact (C13BipartiteDefects.member part c _).mpr (inA x ha)
      have s := (neighbors_spec.mp hn).1
      simpa only [Bool.not_not] using s
    have impossible := Finset.card_le_card union
    rw [Finset.card_union_of_disjoint dis,ca,nSize,small] at impossible
    omega
  obtain ⟨x,xa,xy⟩ := nearby
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp xa
  let swap := Equiv.swap (0 : Fin 13) i
  let seq (k : Fin 26) := if parity : k.val%2=0 then a (swap ⟨k.val/2,by have := k.isLt;omega⟩)
    else b ⟨k.val/2,by have := k.isLt;omega⟩
  have start : seq 0=a i := by simp [seq,swap]
  have hits (k : Fin 26) : seq k∈A∨seq k∈B := by
    unfold seq
    split
    · exact .inl (Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩)
    exact .inr (Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩)
  have sep : Disjoint A B := Finset.disjoint_left.mpr (fun z ha hb=>by
    have impossible : c= !c := (inA z ha).symm.trans (inB z hb)
    cases c <;> simp at impossible)
  have injective : Function.Injective seq := by
    intro u v agree
    have fitU := u.isLt
    have fitV := v.isLt
    unfold seq at agree
    split at agree <;> split at agree
    · have h := congrArg Fin.val (swap.injective (a.injective agree))
      exact Fin.ext (by change u.val/2=v.val/2 at h;omega)
    · exact (Finset.disjoint_left.mp sep (Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩)
          (agree.symm ▸ Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩)).elim
    · exact (Finset.disjoint_left.mp sep (Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩)
          (agree ▸ Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩)).elim
    have h := congrArg Fin.val (b.injective agree)
    exact Fin.ext (by change u.val/2=v.val/2 at h;omega)
  have next (k : Fin 25) :
      H.Adj (seq ⟨k.val,by have := k.isLt;omega⟩) (seq ⟨k.val+1,by have := k.isLt;omega⟩) := by
    unfold seq
    simp only [Fin.val_mk]
    split <;> split
    · omega
    · exact pair _ _
    · exact H.symmetric (pair _ _)
    omega
  let R : Path H.Adj 26 := ⟨seq,injective,next⟩
  let Q := rev R @H.symmetric
  have outside : y∉Set.range Q.vertex := by
    rintro ⟨k,eq⟩
    change seq _=y at eq
    rcases hits _ with ha|hb
    · rw [eq] at ha
      exact (by cases c <;> decide : c≠ !c) ((inA _ ha).symm.trans ((C13BipartiteDefects.member part _ _).mp onB))
    rw [eq] at hb
    exact yOut hb
  have terminal : Q.vertex 25=a i := start
  have yNear : H.Adj y (a i) := (neighbors_spec.mp xy).2
  exact absent ⟨append Q y outside (terminal.symm ▸ H.symmetric yNear)⟩

#print axioms recruit
end Erdos556External.C13Order49RemainderPath27
