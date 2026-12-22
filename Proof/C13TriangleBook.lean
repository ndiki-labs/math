module
import all C13Frontier
import all Erdos556External.BicycleCyclePair

/-! Christian Hissibini, private. Translate each incidence of an exterior
path by the position on the path. A collision inserts a segment into the
cycle, growing its length by exactly two. -/
namespace Erdos556External.OddContactPath
open RamseyC9
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {n c : Nat} {G : Graph n} {L : List (Fin n)}

def Has (G : Graph n) (L : List (Fin n)) (c : Nat) :=
  ∃ C : Fin c→Fin n,Function.Injective C ∧ (∀ i,C i∈L) ∧ ∀ i,G.Adj (C i) (C (cycleStep i 1))

structure Rim (G : Graph n) (L : List (Fin n)) (c : Nat) where
  good : 3≤c
  C : Fin c→Fin n
  once : Function.Injective C
  inside : ∀ i,C i∈L
  edge : ∀ i,G.Adj (C i) (C (cycleStep i 1))
  absent : ¬Has G L (c+2)

def Fresh (R : Rim G L c) (x : Fin n) := x∈L ∧ ∀ i,x≠R.C i

variable (R : Rim G L c)

noncomputable def rows (x : Fin n) := Finset.univ.filter (fun i=>G.Adj x (R.C i))
noncomputable def weight (x : Fin n) := (rows R x).card

theorem mem_rows (x : Fin n) (i : Fin c) : i∈rows R x ↔ G.Adj x (R.C i) := by simp [rows]

theorem rotate (k : Nat) : Function.Injective (fun i : Fin c=>cycleStep i k) := by
  intro a b eq
  have e : a.val+k ≡ b.val+k [MOD c] := congrArg Fin.val eq
  have v : a.val%c=b.val%c := Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) e
  rw [Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] at v
  exact Fin.ext v

theorem rotate_twice (i : Fin c) (a b : Nat) :
    cycleStep (cycleStep i a) b=cycleStep i (a+b) := by
  apply Fin.ext
  change ((i.val+a)%c+b)%c=(i.val+(a+b))%c
  rw [Nat.mod_add_mod,Nat.add_assoc]

theorem rotate_zero (i : Fin c) : cycleStep i 0=i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem rotate_full (i : Fin c) : cycleStep i c=i := by
  apply Fin.ext
  change (i.val+c)%c=i.val
  rw [Nat.mod_eq_sub_mod (by omega : i.val+c≥c),Nat.add_sub_cancel,Nat.mod_eq_of_lt i.isLt]

theorem rotate_inj (i : Fin c) {a b} (l : a<c) (h : b<c) (eq : cycleStep i a=cycleStep i b) : a=b := by
  have e : i.val+a ≡ i.val+b [MOD c] := congrArg Fin.val eq
  have v : a%c=b%c := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) e
  simpa only [Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt h] using v

theorem insert_path (P : List (Fin n)) (nd : P.Nodup)
    (clean : ∀ x∈P,Fresh R x) (chain : P.IsChain G.Adj)
    (a d : Nat) (i : Fin c) (fit : a+d<P.length) (one : 0<d) (short : d<c)
    (first : G.Adj (P[a]'(by omega)) (R.C i)) (last : G.Adj P[a+d] (R.C (cycleStep i d))) : False := by
  let f := fun t : Nat=>if h : t≤d then P[a+t]'(by omega) else R.C (cycleStep i (t-1))
  have inside (t : Nat) : f t∈L := by
    dsimp [f]
    split
    · exact (clean _ (List.getElem_mem _)).1
    exact R.inside _
  have injF (a' b' : Nat) (ba : a'<c+2) (bb : b'<c+2) (eq : f a'=f b') : a'=b' := by
    dsimp [f] at eq
    split_ifs at eq with u v v
    · have := nd.eq_of_getElem_eq _ _ eq
      omega
    · exact False.elim ((clean _ (List.getElem_mem _)).2 _ eq)
    · exact False.elim ((clean _ (List.getElem_mem _)).2 _ eq.symm)
    have step := R.once eq
    have result : a'-1=b'-1 := by
      by_cases top : a'=c+1
      · rw [show a'-1=c by omega,rotate_full] at step
        by_cases same : b'=c+1
        · omega
        have e:=rotate_inj i (by omega : b'-1<c) (by omega : 0<c)
          (step.symm.trans (rotate_zero i).symm)
        omega
      by_cases other : b'=c+1
      · rw [show b'-1=c by omega,rotate_full] at step
        have e:=rotate_inj i (by omega : a'-1<c) (by omega : 0<c)
          (step.trans (rotate_zero i).symm)
        omega
      exact rotate_inj i (by omega) (by omega) step
    omega
  have adjacent (t : Nat) (below : t<c+1) : G.Adj (f t) (f (t+1)) := by
    dsimp [f]
    split_ifs with u v v
    · simpa only [Nat.add_assoc] using List.isChain_iff_getElem.mp chain (a+t) (by omega)
    · have : t=d := by omega
      subst t
      simpa only [Nat.add_sub_cancel] using last
    · omega
    simpa only [rotate_twice,show t-1+1=t by omega,Nat.add_sub_cancel] using R.edge (cycleStep i (t-1))
  apply R.absent
  refine ⟨fun j=>f j.val,fun a b eq=>Fin.ext (injF a.val b.val a.isLt b.isLt eq),fun j=>inside j.val,?_⟩
  intro j
  change G.Adj (f j.val) (f ((j.val+1)%(c+2)))
  by_cases before : j.val<c+1
  · rw [Nat.mod_eq_of_lt (by omega : j.val+1<c+2)]
    exact adjacent _ before
  rw [show j.val=c+1 by omega,show c+1+1=c+2 by omega,Nat.mod_self]
  simpa only [f,dite_eq_right (show ¬c+1≤d by omega),dite_eq_left (Nat.zero_le _),Nat.add_sub_cancel,
    rotate_full,Nat.add_zero] using G.symmetric first

theorem bound (P : List (Fin n)) (nd : P.Nodup)
    (clean : ∀ x∈P,Fresh R x) (chain : P.IsChain G.Adj) (short : P.length≤c) :
    ∑ x∈P.toFinset,weight R x ≤ c := by
  classical
  let F (a : Fin P.length) := (rows R (P.get a)).image (fun i=>cycleStep i (P.length-a.val))
  have apart (a b : Fin P.length) (lt : a.val<b.val) : Disjoint (F a) (F b) := by
    apply Finset.disjoint_left.mpr
    intro z left right
    obtain ⟨i,hi,e⟩:=Finset.mem_image.mp left
    obtain ⟨j,hj,h⟩:=Finset.mem_image.mp right
    have ij : cycleStep i (b.val-a.val)=j := by
      apply rotate (P.length-b.val)
      dsimp only
      rw [rotate_twice,show b.val-a.val+(P.length-b.val)=P.length-a.val by omega]
      exact e.trans h.symm
    apply insert_path R P nd clean chain a.val (b.val-a.val) i (by omega) (by omega)
      (by omega) ((mem_rows R _ _).mp hi)
    simp only [ij,show a.val+(b.val-a.val)=b.val by omega]
    exact (mem_rows R _ _).mp hj
  have clear : (↑(Finset.univ : Finset (Fin P.length)) : Set (Fin P.length)).PairwiseDisjoint F := by
    intro a _ b _ ne
    rcases lt_or_gt_of_ne (show a.val≠b.val from fun h=>ne (Fin.ext h)) with lt|gt
    · exact apart a b lt
    exact (apart b a gt).symm
  calc
    _ = ∑ j : Fin P.length, (F j).card := by
      symm
      apply Finset.sum_bij (fun j _=>P.get j)
      · exact fun j _=>List.mem_toFinset.mpr (P.get_mem j)
      · exact fun i _ j _ e=>Fin.ext (nd.eq_of_getElem_eq i.isLt j.isLt e)
      · intro x hx
        obtain ⟨j,mem,eq⟩:=List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
        exact ⟨⟨j,mem⟩,Finset.mem_univ _,eq⟩
      exact fun j _=>Finset.card_image_of_injective _ (rotate _)
    _ = (Finset.univ.biUnion F).card := (Finset.card_biUnion clear).symm
    _ ≤ c := by simpa using Finset.card_le_univ (Finset.univ.biUnion F)

#print axioms bound
end Erdos556External.OddContactPath


namespace Erdos556External.OddContactPath
open RamseyC9
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {n c : Nat} {G : Graph n} {L : List (Fin n)}

def TriangleFree (G : Graph n) (L : List (Fin n)) :=
  ∀ x∈L,∀ y∈L,∀ z∈L,G.Adj x y→G.Adj y z→G.Adj z x→False

theorem half (S : Finset (Fin c)) (clear : ∀ i∈S,cycleStep i 1∉S) : S.card≤c/2 := by
  let T:=S.image (fun i=>cycleStep i 1)
  have size : T.card=S.card := Finset.card_image_of_injective _ (rotate _)
  have apart : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    rintro a first last
    obtain ⟨i,h,rfl⟩:=Finset.mem_image.mp last
    exact clear i h first
  have cap := Finset.card_le_univ (S∪T)
  rw [Finset.card_union_of_disjoint apart,size,Fintype.card_fin] at cap
  omega

variable (R : Rim G L c) (tri : TriangleFree G L)
include tri

theorem single {x : Fin n} (hx : x∈L) : weight R x≤c/2 := by
  apply half
  intro i left right
  exact tri x hx (R.C i) (R.inside _) _ (R.inside _) ((mem_rows R _ _).mp left)
    (R.edge _) (G.symmetric ((mem_rows R _ _).mp right))

theorem pair {x y : Fin n} (hx : Fresh R x) (hy : Fresh R y) (edge : G.Adj x y) :
    weight R x+weight R y≤c/2 := by
  have apart : Disjoint (rows R x) (rows R y) := by
    apply Finset.disjoint_left.mpr
    intro i h k
    exact tri _ hx.1 _ hy.1 _ (R.inside _) edge ((mem_rows R _ _).mp k)
      (G.symmetric ((mem_rows R _ _).mp h))
  have cross (u v : Fin n) (hu : Fresh R u) (hv : Fresh R v) (adj : G.Adj u v)
      (i : Fin c) (left : i∈rows R u) (right : cycleStep i 1∈rows R v) : False := by
    have same : u≠v := by rintro rfl;exact G.loopless _ adj
    exact insert_path R [u,v] (by simp [same]) (by simp [hu,hv]) (by simp [adj]) 0 1 i
      (by simp) (by decide) (by have := R.good;omega)
      ((mem_rows R _ _).mp left) ((mem_rows R _ _).mp right)
  unfold weight
  rw [←Finset.card_union_of_disjoint apart]
  apply half
  intro i left right
  rcases Finset.mem_union.mp left with a|a <;> rcases Finset.mem_union.mp right with b|b
  · exact tri x hx.1 _ (R.inside _) _ (R.inside _) ((mem_rows R _ _).mp a)
      (R.edge _) (G.symmetric ((mem_rows R _ _).mp b))
  · exact cross _ _ hx hy edge i a b
  · exact cross _ _ hy hx (G.symmetric edge) i a b
  exact tri y hy.1 _ (R.inside _) _ (R.inside _) ((mem_rows R _ _).mp a)
    (R.edge _) (G.symmetric ((mem_rows R _ _).mp b))

#print axioms pair
end Erdos556External.OddContactPath


/-! Christian Hissibini, private. Charge the incidence mass of a maximal
alternating path and a disjoint set of neighbours of its first vertex. -/
namespace Erdos556External.OddContactPath
open RamseyC9
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000

def cutoff (c : Nat) := if c≤7 then 2 else 3
def rate (c d : Nat) :=
  if c=5 then 10 else if c=7 then 15 else if c=9 then 20 else if d≤11 then 25 else 24

def Allowed (c : Nat) := c=5 ∨ c=7 ∨ c=9 ∨ c=11

private theorem payment {c d t w y a s : Nat} (cases : Allowed c) (stock : 10≤d)
    (positive : 1≤t) (minimum : cutoff c≤w) (maximum : w≤c/2)
    (mass : w+(t-1)*cutoff c≤s) (cap : s≤w+(t-1)*(c/2))
    (volume : d≤w+(t-1)+y) (pair : w+a≤c/2) (low : a<cutoff c)
    (path : s+a≤c) : 10*(s+y*a)≤rate c d*(t+y) := by
  have small : a≤2 := by unfold cutoff at low;split at low<;>omega
  have opts : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;> rcases opts with rfl|rfl|rfl <;>
    norm_num [cutoff,rate] at * <;> (try split) <;> omega

variable {n c d : Nat} {G : Graph n} {L : List (Fin n)}
  (R : Rim G L c) (tri : TriangleFree G L)

noncomputable def sum (A : Finset (Fin n)) := ∑ x∈A,weight R x

theorem sum_cap {A : Finset (Fin n)} {h} (each : ∀ x∈A,weight R x≤h) :
    sum R A≤A.card*h := by
  calc
    _ ≤ ∑ _∈A,h := Finset.sum_le_sum each
    _ = _ := by simp [smul_eq_mul]

theorem sum_floor {A : Finset (Fin n)} {h} (each : ∀ x∈A,h≤weight R x) :
    A.card*h≤sum R A := by
  calc
    _ = ∑ _∈A,h := by simp [smul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum each

theorem sum_mono {A B : Finset (Fin n)} (sub : A⊆B) : sum R A≤sum R B :=
  Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>Nat.zero_le _)

theorem sum_drop {A S : Finset (Fin n)} (sub : S⊆A) :
    sum R (A\S)+sum R S=sum R A := Finset.sum_sdiff sub

structure Trail (A : Finset (Fin n)) (x : Fin n) (P : List (Fin n)) : Prop where
  start : x∈A
  shape : ∃ tail,P=x::tail
  nodup : P.Nodup
  clean : ∀ z∈P,Fresh R z
  chain : P.IsChain G.Adj
  short : P.length≤c
  many : P.length+1≤2*(A∩P.toFinset).card

theorem longest (A : Finset (Fin n)) (nonempty : A.Nonempty)
    (fresh : ∀ x∈A,Fresh R x) :
    ∃ x P,Trail R A x P ∧ ∀ y Q,Trail R A y Q→Q.length≤P.length := by
  classical
  obtain ⟨x,hx⟩:=nonempty
  let Pred (l : Nat) := ∃ y P,Trail R A y P ∧ P.length=l
  have small : 1≤c := by have := R.good;omega
  have first : Pred 1 := by
    refine ⟨x,[x],⟨hx,⟨[],rfl⟩,by simp,by simp [fresh x hx],by simp,small,?_⟩,rfl⟩
    have nz : 0<(A∩[x].toFinset).card:=Finset.card_pos.mpr ⟨x,by simp [hx]⟩
    simp only [List.length_singleton];omega
  obtain ⟨y,P,h,e⟩:=Nat.findGreatest_spec (P:=Pred) small first
  exact ⟨y,P,h,fun z Q hQ=>e.symm ▸ Nat.le_findGreatest (P:=Pred) hQ.short ⟨z,Q,hQ,rfl⟩⟩

theorem room {A : Finset (Fin n)} {x P} (T : Trail R A x P)
    (cases : Allowed c) (high : ∀ z∈A,cutoff c≤weight R z) :
    sum R (A∩P.toFinset)≤c ∧ P.length+2≤c := by
  let S := A∩P.toFinset
  have total : sum R S≤c := (sum_mono R Finset.inter_subset_right).trans
    (bound R P T.nodup T.clean T.chain T.short)
  have cost : S.card*cutoff c≤c :=
    (sum_floor R (A:=S) (fun z hz=>high z (Finset.mem_inter.mp hz).1)).trans total
  have width : P.length+1≤2*S.card:=T.many
  refine ⟨total,?_⟩
  unfold cutoff at cost
  rcases cases with rfl|rfl|rfl|rfl <;>norm_num at cost <;>omega

theorem blocked {A : Finset (Fin n)} {x P} (T : Trail R A x P)
    (top : ∀ y Q,Trail R A y Q→Q.length≤P.length) (space : P.length+2≤c)
    (fresh : ∀ z∈A,Fresh R z)
    {y z : Fin n} (hy : Fresh R y) (out : y∉P) (left : G.Adj x y)
    (hz : z∈A) (right : G.Adj y z) : z∈P := by
  by_contra missed
  have diff : z≠y := by rintro rfl;exact G.loopless _ right
  have h : Trail R A z (z::y::P) := by
    refine ⟨hz,⟨_,rfl⟩,?_,?_,?_,by simp only [List.length_cons];omega,?_⟩
    · simp [T.nodup,diff,missed,out]
    · simp only [List.mem_cons];rintro w (rfl|rfl|hw)
      · exact fresh _ hz
      · exact hy
      exact T.clean _ hw
    · rw [List.isChain_cons_cons]
      refine ⟨G.symmetric right,?_⟩
      have ordered := T.chain
      obtain ⟨tail,rfl⟩:=T.shape
      exact List.isChain_cons_cons.mpr ⟨G.symmetric left,ordered⟩
    let S:=A∩P.toFinset
    have old : P.length+1≤2*S.card:=T.many
    have sub : insert z S⊆A∩(z::y::P).toFinset := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl|hw
      · simp [hz]
      obtain ⟨a,b⟩:=Finset.mem_inter.mp hw
      simp [a,b]
    have plus:=Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem (by simp [S,missed] : z∉S)] at plus
    simp only [List.length_cons];omega
  have impossible:=top _ _ h
  simp at impossible

def Current (E A : Finset (Fin n)) :=
  A⊆E ∧ ∀ x∈A,cutoff c≤weight R x→∀ y∈E,G.Adj x y→y∈A

include tri

theorem charge (cases : Allowed c) (stock : 10≤d)
    (E : Finset (Fin n)) (fresh : ∀ x∈E, Fresh R x)
    (degree : ∀ x∈E,d≤weight R x+(E.filter (fun y=>G.Adj x y)).card)
    (A : Finset (Fin n)) (now : Current R E A)
    (need : ∃ x∈A,cutoff c≤weight R x) :
    ∃ D : Finset (Fin n),D⊆A ∧ D.Nonempty ∧ Current R E (A\D) ∧
      10*sum R D≤rate c d*D.card := by
  classical
  let H:=A.filter (fun x=>cutoff c≤weight R x)
  have present : H.Nonempty := by
    obtain ⟨x,hx,heavy⟩:=need
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,heavy⟩⟩
  have inH (x) (hx : x∈H) : Fresh R x := fresh x (now.1 (Finset.mem_filter.mp hx).1)
  have big (x) (hx : x∈H) : cutoff c≤weight R x := (Finset.mem_filter.mp hx).2
  obtain ⟨x,P,T,top⟩:=longest R H present inH
  obtain ⟨total,space⟩:=room R T cases big
  let S := H∩P.toFinset
  let N := E.filter (fun y=>G.Adj x y)
  let Y := N\P.toFinset
  have hx:=T.start
  have xA : x∈A := (Finset.mem_filter.mp hx).1
  have xS : x∈S := Finset.mem_inter.mpr ⟨hx,List.mem_toFinset.mpr (by
    obtain ⟨tail,h⟩:=T.shape;rw [h];simp)⟩
  have pos : 1≤S.card := Finset.card_pos.mpr ⟨x,xS⟩
  have heavy := big x hx
  have boundX := single R tri (inH x hx).1
  have each (y) (hy : y∈N) : weight R x+weight R y≤c/2 ∧ weight R y<cutoff c := by
    obtain ⟨mem,link⟩:=Finset.mem_filter.mp hy
    have sum2 := pair R tri (inH x hx) (fresh y mem) link
    refine ⟨sum2,?_⟩
    unfold cutoff at heavy ⊢
    rcases cases with rfl|rfl|rfl|rfl <;>norm_num at heavy sum2 ⊢ <;>omega
  have dis : Disjoint S N := by
    apply Finset.disjoint_left.mpr
    exact fun z hz mem=>Nat.not_lt.mpr (big z (Finset.mem_inter.mp hz).1) (each z mem).2
  have yN : Y⊆N := Finset.sdiff_subset
  have disY := dis.mono_right yN
  have apart : S∪Y⊆A := by
    intro z hz
    rcases Finset.mem_union.mp hz with inS|inY
    · exact (Finset.mem_filter.mp (Finset.mem_inter.mp inS).1).1
    obtain ⟨external,link⟩:=Finset.mem_filter.mp (yN inY)
    exact now.2 _ xA heavy _ external link
  refine ⟨S∪Y,apart,⟨x,Finset.mem_union_left _ xS⟩,?_,?_⟩
  · refine ⟨Finset.sdiff_subset.trans now.1,?_⟩
    intro z hz thick y member e
    obtain ⟨zA,out⟩:=Finset.mem_sdiff.mp hz
    have zH : z∈H := Finset.mem_filter.mpr ⟨zA,thick⟩
    refine Finset.mem_sdiff.mpr ⟨now.2 _ zA thick _ member e,?_⟩
    intro closed
    rcases Finset.mem_union.mp closed with inS|inY
    · have large:=big y (Finset.mem_inter.mp inS).1
      have collision:=pair R tri (inH z zH) (fresh y member) e
      unfold cutoff at large thick
      rcases cases with rfl|rfl|rfl|rfl <;>norm_num at large thick collision <;>omega
    obtain ⟨inN,miss⟩:=Finset.mem_sdiff.mp inY
    have zP := blocked R T top space inH (fresh y member) (fun h=>miss (List.mem_toFinset.mpr h))
      (Finset.mem_filter.mp inN).2 zH (G.symmetric e)
    exact out (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨zH,List.mem_toFinset.mpr zP⟩))
  have capacity : d≤weight R x+(S.card-1)+Y.card := by
    have sub : S∪(N∩P.toFinset)⊆P.toFinset :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have count:=Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint (dis.mono_right Finset.inter_subset_left),
      List.toFinset_card_of_nodup T.nodup] at count
    have totalN : Y.card+(N∩P.toFinset).card=N.card := Finset.card_sdiff_add_card_inter N _
    have high : d≤weight R x+N.card:=degree x (now.1 xA)
    have limit : P.length+1≤2*S.card:=T.many
    omega
  have mass : weight R x+(S.card-1)*cutoff c ≤ sum R S := by
    have base := sum_floor R (A:=S.erase x) (h:=cutoff c)
      (fun z hz=>big z (Finset.mem_inter.mp (Finset.mem_of_mem_erase hz)).1)
    rw [Finset.card_erase_of_mem xS] at base
    unfold sum at *
    rw [←Finset.add_sum_erase S (weight R) xS]
    exact Nat.add_le_add_left base _
  have topMass : sum R S≤weight R x+(S.card-1)*(c/2) := by
    have base := sum_cap R (A:=S.erase x) (h:=c/2)
      (fun z hz=>single R tri (inH z (Finset.mem_inter.mp (Finset.mem_of_mem_erase hz)).1).1)
    rw [Finset.card_erase_of_mem xS] at base
    unfold sum at *
    rw [←Finset.add_sum_erase S (weight R) xS]
    exact Nat.add_le_add_left base _
  let a:=min (cutoff c-1) (min (c/2-weight R x) (c-sum R S))
  have capY : sum R Y≤Y.card*a := by
    apply sum_cap
    intro y hy
    obtain ⟨h,off⟩:=Finset.mem_sdiff.mp hy
    obtain ⟨member,e⟩:=Finset.mem_filter.mp h
    have p : weight R x+weight R y≤c/2 ∧ weight R y<cutoff c:=each y h
    have outside : y∉P := fun present=>off (List.mem_toFinset.mpr present)
    have clean : ∀ z∈y::P,Fresh R z := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|old
      · exact fresh _ member
      exact T.clean _ old
    have ordered : (y::P).IsChain G.Adj := by
      have q:=T.chain
      obtain ⟨tail,rfl⟩:=T.shape
      exact List.isChain_cons_cons.mpr ⟨G.symmetric e,q⟩
    have full:=bound R _ (List.nodup_cons.mpr ⟨outside,T.nodup⟩) clean ordered (by simp;omega)
    rw [List.toFinset_cons,Finset.sum_insert off] at full
    have subset : sum R S ≤ ∑ z∈P.toFinset,weight R z := sum_mono R Finset.inter_subset_right
    dsimp only [a]
    omega
  have full : sum R S≤c:=total
  have cutoffPos : 1≤cutoff c:=by unfold cutoff;split<;>omega
  have pay := payment (c:=c) (d:=d) (a:=a) cases stock pos heavy boundX mass topMass capacity
    (by unfold a;omega) (by unfold a;omega) (by unfold a;omega)
  have same : sum R (S∪Y)=sum R S+sum R Y := Finset.sum_union disY
  rw [same,Finset.card_union_of_disjoint disY]
  omega

theorem budget (cases : Allowed c) (stock : 10≤d)
    (E : Finset (Fin n)) (fresh : ∀ x∈E, Fresh R x)
    (degree : ∀ x∈E,d≤weight R x+(E.filter (fun y=>G.Adj x y)).card) :
    10*sum R E≤rate c d*E.card := by
  classical
  suffices ∀ A : Finset (Fin n),Current R E A → 10*sum R A≤rate c d*A.card from
    this E ⟨Finset.Subset.refl _,fun _ _ _ _ h _=>h⟩
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro now
    by_cases need : ∃ x∈A,cutoff c≤weight R x
    · obtain ⟨D,sub,positive,later,cost⟩:=charge R tri cases stock E fresh degree A now need
      have smaller : A\D ⊂ A := by
        refine ⟨Finset.sdiff_subset,?_⟩
        obtain ⟨x,hx⟩:=positive
        exact fun h=>(Finset.mem_sdiff.mp (h (sub hx))).2 hx
      have paid:=ih (A\D) smaller later
      have amount:=sum_drop R sub
      have length : (A\D).card+D.card=A.card := by
        rw [Finset.card_sdiff_of_subset sub]
        exact Nat.sub_add_cancel (Finset.card_le_card sub)
      conv_rhs => rw [←length,Nat.mul_add]
      omega
    push Not at need
    have capped:=sum_cap R (A:=A) (h:=cutoff c-1) (fun z hz=>by have := need z hz;omega)
    have coeff : 10*(cutoff c-1)≤rate c d := by
      rcases cases with rfl|rfl|rfl|rfl <;> norm_num [cutoff,rate]
      split <;>omega
    calc
      _ ≤ 10*(A.card*(cutoff c-1)) := Nat.mul_le_mul_left _ capped
      _ = 10*(cutoff c-1)*A.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ coeff

#print axioms budget
end Erdos556External.OddContactPath


namespace Erdos556External.C13Triangle
open Erdos556 RamseyC9 C13DenseCore OddContactPath
open ActualOddBase ActualCoreComponents
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 32768

variable {G : Graph 49} {c : Nat}

private theorem numbers {s c : Nat} (low : 25≤s) (high : s≤49) (cases : Allowed c) :
    cap (s-c)+(c*(c/2))/2+rate c (floor s)*(s-c)/10≤cap s := by
  have table : ∀ j : Fin 50,25≤j.val → ∀ l : Fin 12,
      (l.val=5 ∨ l.val=7 ∨ l.val=9 ∨ l.val=11) →
      cap (j.val-l.val)+(l.val*(l.val/2))/2+
        rate l.val (floor j.val)*(j.val-l.val)/10≤cap j.val := by decide +kernel
  have bound : c<12 := by unfold Allowed at cases;omega
  exact table ⟨s,by omega⟩ low ⟨c,bound⟩ cases

theorem excluded (K : Core G) (tri : TriangleFree G K.vertices)
    (R : Rim G K.vertices c) (cases : Allowed c) : False := by
  classical
  let X:=(List.finRange c).map R.C
  let U:=K.vertices.filter (fun x=>decide (x∉X))
  have xnd : X.Nodup := (List.nodup_finRange _).map R.once
  have und : U.Nodup := K.once.filter _
  have ext (x : Fin 49) : x∈U ↔ x∈K.vertices ∧ x∉X := by simp [U]
  have inX (i : Fin c) : R.C i∈X := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  have fresh (x) (mem : x∈U.toFinset) : Fresh R x := by
    obtain ⟨old,off⟩:=(ext x).mp (List.mem_toFinset.mp mem)
    exact ⟨old,fun i h=>off (h.symm ▸ inX i)⟩
  have part : (U++X).Perm K.vertices := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr
      ⟨und,xnd,fun x hx _ hy eq=>(ext x |>.mp hx).2 (eq.symm ▸ hy)⟩) K.once).mpr
    intro x
    rw [List.mem_append,ext]
    constructor
    · rintro (h|h)
      · exact h.1
      obtain ⟨i,_,rfl⟩:=List.mem_map.mp h
      exact R.inside _
    intro h
    by_cases here:x∈X
    · exact Or.inr here
    exact Or.inl ⟨h,here⟩
  have cyl : X.length=c := by simp [X]
  have order := part.length_eq
  rw [List.length_append,cyl] at order
  have card : U.toFinset.card=K.vertices.length-c := by
    rw [List.toFinset_card_of_nodup und];omega
  have rows (x : Fin 49) : G.degreeIn X x=weight R x := by
    rw [Graph.degreeIn,List.countP_map]
    unfold weight OddContactPath.rows
    rw [←List.toFinset_finRange]
    exact (List.nodup_finRange _).card_eq_countP.symm
  have stock : 10≤floor K.vertices.length := by unfold floor;split_ifs<;>omega
  have degrees (x) (mem : x∈U.toFinset) :
      floor K.vertices.length≤weight R x+(U.toFinset.filter (fun y=>G.Adj x y)).card := by
    have large:=K.minimum x (fresh x mem).1
    have full : G.degreeIn K.vertices x=G.degreeIn (U++X) x:=part.symm.countP_eq _
    have eq : (U.toFinset.filter (fun y=>G.Adj x y)).card=G.degreeIn U x:=und.card_eq_countP
    rw [full,Graph.degreeIn_append,rows] at large
    rw [eq,add_comm];exact large
  have charged:=budget R tri cases stock U.toFinset fresh degrees
  rw [card] at charged
  have inner : 2*G.edgeCountIn X≤c*(c/2) := by
    rw [←G.degree_sum]
    have eq : (X.map (G.degreeIn X)).sum=sum R X.toFinset := by
      rw [←List.sum_toFinset _ xnd]
      exact Finset.sum_congr rfl (fun x _=>rows x)
    rw [eq]
    have small := sum_cap R (A:=X.toFinset) (h:=c/2) (by
      intro x hx
      obtain ⟨i,_,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hx)
      exact single R tri (R.inside _))
    rwa [List.toFinset_card_of_nodup xnd,cyl] at small
  have cost : (U.map (G.degreeIn X)).sum=sum R U.toFinset := by
    rw [←List.sum_toFinset _ und]
    exact Finset.sum_congr rfl (fun x _=>rows x)
  have total:=G.edgeCountIn_perm part
  rw [G.edgeCountIn_append,cost] at total
  have cycle:=R.good
  have outside:=K.proper U und (by omega)
  rw [show U.length=K.vertices.length-c by omega] at outside
  have debit:=numbers K.lower K.upper cases
  have high:=K.dense
  omega

theorem seed (K : Core G) (odd :
    ¬∃ part : {v : Fin 49 // v∈K.vertices}→Bool,∀ x y : {v : Fin 49 // v∈K.vertices},
        G.Adj x.val y.val → part x≠part y) :
    ∃ k,3≤k ∧ k≤7 ∧ k%2=1 ∧ Has G K.vertices k := by
  classical
  let L:=K.vertices
  let V:={v : Fin 49 // v∈L}
  let H : SimpleGraph V:=(InitialCoreConnectivity.actualGraph G).induce {v|v∈L}
  let e:=Fintype.equivFin V
  let J:=labelled H
  have nonbip : ¬J.Bipartite := by
    rintro ⟨part,proper⟩
    apply odd
    refine ⟨fun v=>part (e v),?_⟩
    intro x y h
    apply proper (e x) (e y)
    change H.Adj (e.symm (e x)) (e.symm (e y))
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact h
  obtain ⟨g,⟨C⟩⟩:=(c9General% RamseyC9.Graph.shortestOddCycle_of_nonbipartite) nonbip
  let δ:=floor L.length
  have minimum (v) : δ≤J.degreeIn (List.finRange (Fintype.card V)) v := by
    unfold J
    rw [labelled_degree]
    have same := family_degree G L K.once (e.symm v)
    have sameCard {α : Type} (left right : Fintype α) :
        @Fintype.card α left = @Fintype.card α right :=
      (@Nat.card_eq_fintype_card α left).symm.trans (@Nat.card_eq_fintype_card α right)
    exact (K.minimum _ (e.symm v).property).trans_eq (same.symm.trans (sameCard _ _))
  have size : Fintype.card V=L.length := family_order L K.once
  have degree : 10≤δ ∧ Fintype.card V≤4*δ := by
    have hi : L.length≤49:=K.upper
    unfold δ floor;split_ifs <;>omega
  have lower:=((c9General% RamseyC9.Graph.ShortestOddCycle.lengthGe) C)
  have isOdd:=((c9General% RamseyC9.Graph.ShortestOddCycle.odd) C)
  have small : g≤7 := by
    by_contra large
    have bound : (δ-2+2)*g≤2*Fintype.card V :=
      (c9General% RamseyC9.Graph.ShortestOddCycle.degree_le_twice_order) C
        (by omega) (by intro v;have h:=minimum v;omega)
    rw [show δ-2+2=δ by omega] at bound
    have many := Nat.mul_le_mul_left δ (by omega : 9≤g)
    omega
  let P:Fin g→Fin (Fintype.card V):=(c9General% RamseyC9.Graph.ShortestOddCycle.cycle) C
  have once : Function.Injective P:=(c9General% RamseyC9.Graph.ShortestOddCycle.injective) C
  exact ⟨g,by omega,small,by omega,fun i=>(e.symm (P i)).val,
    Subtype.val_injective.comp (e.symm.injective.comp once),fun i=>(e.symm (P i)).property,
    (c9General% RamseyC9.Graph.ShortestOddCycle.rim) C⟩

theorem contains (K : Core G) (odd :
    ¬∃ part : {v : Fin 49 // v∈K.vertices}→Bool,∀ x y : {v : Fin 49 // v∈K.vertices},
        G.Adj x.val y.val → part x≠part y)
    (absent : ¬Has G K.vertices 13) : ¬TriangleFree G K.vertices := by
  classical
  intro tri
  obtain ⟨k,lo,hi,oddK,ring⟩:=seed K odd
  let f (l : Nat) := l%2=1 ∧ 3≤l ∧ Has G K.vertices l
  let c:=Nat.findGreatest f 11
  have m : c≤11 := Nat.findGreatest_le _
  have found : f c:=Nat.findGreatest_spec (P:=f) (m:=k) (by omega) ⟨oddK,lo,ring⟩
  obtain ⟨o,l,C,once,inside,edge⟩:=found
  have old : c≠3 := by
    intro eq
    have bad : Has G K.vertices 3 := eq ▸ (show Has G K.vertices c from ⟨C,once,inside,edge⟩)
    obtain ⟨D,_,h,e⟩:=bad
    exact tri _ (h 0) _ (h 1) _ (h 2) (e 0) (e 1) (e 2)
  have allowed : Allowed c := by unfold Allowed;omega
  apply excluded K tri ⟨l,C,once,inside,edge,?_⟩ allowed
  intro better
  by_cases short : c+2≤11
  · have bigger : c+2≤c:=Nat.le_findGreatest (P:=f) short ⟨by omega,by omega,better⟩
    omega
  exact absent ((show c+2=13 by omega) ▸ better)

theorem frontier (colour : Erdos556.EdgeColouring 49) (sym : ∀ x y,colour x y=colour y x)
    (absent : ¬MonochromaticCycle 13 colour) :
    ∃ blue,∃ K : Core (colourGraph colour sym blue),
      (¬TriangleFree (colourGraph colour sym blue) K.vertices) ∧
      ∀ D : Set {v : Fin 49 // v∈K.vertices}, D.ncard<links K.vertices.length →
        (((InitialCoreConnectivity.actualGraph (colourGraph colour sym blue)).induce
           {v|v∈K.vertices}).induce Dᶜ).Connected := by
  obtain ⟨blue,K,odd,network⟩:=C13DenseCore.frontier colour sym absent
  refine ⟨blue,K,contains K odd ?_,network⟩
  rintro ⟨C,once,_,edge⟩
  exact absent ⟨C,once,blue,fun i=>(edge i).2⟩

#print axioms contains
#print axioms frontier
end Erdos556External.C13Triangle
