module
import all OddWideShore
import all Erdos556External.CliqueInsertion
import all OddWideThin
import all Erdos556External.ExteriorBlockReduction
import all Erdos556External.AdaptiveCutCaps

namespace Erdos556External.OddWidePair
open Erdos556 RamseyC9 OddWideShore
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {m : Nat}
variable {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x}
  {c d : Fin 3} {G : Graph (8*m+1)} {A B : Finset (V m)}

noncomputable def missing (G : Graph (8*m+1)) (A B : Finset (V m)) :=
  (A ×ˢ B).filter (fun e=>¬G.Adj e.1 e.2)

def budget (m : Nat) :=
  if m=10 then 1093 else if m=11 then 1323 else if m=12 then 1575 else if m=13 then 1849
  else if m=14 then 2145 else 2463

def edgeLimit (m s : Nat) :=
  if s<6*m then
    if m=10 then 1066 else if m=11 then 1293 else if m=12 then 1542 else if m=13 then 1813
    else if m=14 then 2106 else 2421
  else budget m

def sideLimit (m s : Nat) := if m=15 ∧ s=90 then 55 else 4*m-4
def weight (m : Nat) := if m=15 then 2*m-5 else 2*m-4
def charge (m s t : Nat) :=
  if s<6*m ∧ t<6*m then 1 else if s<6*m ∨ t<6*m then 2 else if m=15 then 4 else 3
def missingFloor (m s t : Nat) := charge m s t*weight m
def need (m : Nat) := ((8*m+1)*(8*m)+2)/3

theorem enough (lo : 10≤m) (hi : m≤15) (s t : Nat) :
    edgeLimit m s + edgeLimit m t < need m + missingFloor m s t := by
  have h : m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=14 ∨ m=15 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold edgeLimit need missingFloor charge weight budget <;> split_ifs <;> omega

structure Cut (G : Graph (8*m+1)) where
  a : Finset (V m)
  b : Finset (V m)
  left : Free G a
  right : Free G b
  apart : Disjoint a b
  lower : 6*m-1≤a.card+b.card
  small : a.card≤sideLimit m (a.card+b.card)
  thin : b.card≤sideLimit m (a.card+b.card)
  budget : G.edgeCount+(missing G a b).card≤edgeLimit m (a.card+b.card)

theorem exact_count (left : Free G A) (right : Free G B) (sep : Disjoint A B) :
    G.edgeCountIn (A∪B).toList+(missing G A B).card=A.card*B.card := by
  have marked : ((A ×ˢ B).filter (fun e=>G.Adj e.1 e.2)).card=
      (A.toList.map (G.degreeIn B.toList)).sum := by
    rw [←List.sum_toFinset _ A.nodup_toList,Finset.toList_toFinset]
    calc
      _ = ∑ e ∈ A ×ˢ B,if G.Adj e.1 e.2 then 1 else 0 := by rw [← Finset.sum_filter];simp
      _ = _ := by
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
        have eq : (B.toList.toFinset.filter (fun y=>G.Adj x y)).card=G.degreeIn B.toList x :=
          B.nodup_toList.card_eq_countP
        rwa [Finset.toList_toFinset] at eq
  have part : (A.toList++B.toList).Perm (A∪B).toList := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr
      ⟨A.nodup_toList,B.nodup_toList,fun x hx y hy e=>Finset.disjoint_left.mp sep
        (Finset.mem_toList.mp hx) (e.symm ▸ Finset.mem_toList.mp hy)⟩) (Finset.nodup_toList _)).mpr
    simp
  have edge:=G.edgeCountIn_perm part
  have lz:=CutEdgeBudget.independent_edges_zero G A.toList
    (fun x hx y hy=>left x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy))
  have rz:=CutEdgeBudget.independent_edges_zero G B.toList
    (fun x hx y hy=>right x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy))
  rw [Graph.edgeCountIn_append,lz,rz,Nat.zero_add,←marked] at edge
  rw [←edge]
  exact (Finset.card_filter_add_card_filter_not (s:=A ×ˢ B) (fun e=>G.Adj e.1 e.2)).trans
    (Finset.card_product _ _)

theorem cell (lo : 10≤m) (cd : c≠d) (no : ¬MonochromaticCycle (2*m+1) colour)
    (left : Free (colourGraph colour sym c) A) (right : Free (colourGraph colour sym d) B) :
    (A∩B).card≤2*m := by
  have colours : ∀ i j:Fin 3,i≠j→∃ k,k≠i ∧ k≠j:=by decide
  obtain ⟨k,kc,kd⟩:=colours c d cd
  have exactColour (x) (hx:x∈(A∩B).toList) (y) (hy:y∈(A∩B).toList) (ne:x≠y) :
      colour x y=k := by
    obtain ⟨xa,xb⟩:=Finset.mem_inter.mp (Finset.mem_toList.mp hx)
    obtain ⟨ya,yb⟩:=Finset.mem_inter.mp (Finset.mem_toList.mp hy)
    exact (CleanedBluePalette.remaining_two_colours k c d _ kc kd cd
      (fun h=>right x xb y yb ⟨ne,h⟩)).resolve_right (fun h=>left x xa y ya ⟨ne,h⟩)
  have short:=CliqueInsertion.clique_length_lt (by omega : 3≤2*m+1)
    _ (Finset.nodup_toList _) colour k exactColour no
  rw [Finset.length_toList] at short;omega

private theorem lowerProduct {x y r b : Nat} (left : r≤x) (right : r≤y)
    (wide : r+b≤x+y) : r*b≤x*y := by
  have h:=Nat.mul_le_mul_left r wide
  rw [Nat.mul_add] at h
  have z : r*(x+y)≤x*y+r*r := by
    obtain ⟨u,hu⟩:=Nat.exists_eq_add_of_le left
    obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le right
    rw [hu,hv]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm u r]
    omega
  omega

private theorem arithmeticAux {a b c d r B T H : Nat} (stock : r+B≤H-1)
    (_total : 2*H-3≤a+b+c+d) (amount : r+B+H≤a+b+c+d) (room : T+r≤a+b+c+d)
    (small : a≤H) (mid : b≤H) (third : c≤H) (last : d≤H)
    (r1 : a+b≤T) (r2 : c+d≤T) (c1 : a+c≤T) (c2 : b+d≤T) :
    r*B≤a*d+b*c := by
  have big (x y z w : Nat) (high : B≤x) (top : x≤H)
      (full : x+y+z+w=a+b+c+d) (first : x+y≤T) (second : x+z≤T) :
      r*B≤x*w+y*z := by
    by_cases fullW : r≤w
    · rw [Nat.mul_comm r B]
      exact (Nat.mul_le_mul high fullW).trans (Nat.le_add_right _ _)
    have yz : (r-w)*B≤y*z := lowerProduct (by omega) (by omega) (by omega)
    have xw : w*B≤x*w := by rw [Nat.mul_comm w B];exact Nat.mul_le_mul_right _ high
    calc
      r*B=(w+(r-w))*B := by rw [show w+(r-w)=r by omega]
      _ ≤ x*w+y*z := by rw [Nat.add_mul];exact Nat.add_le_add xw yz
  by_cases qa : B≤a
  · exact big a b c d qa small rfl r1 c1
  by_cases qb : B≤b
  · rw [Nat.add_comm]
    exact big b a d c qb mid (by omega) (by omega) c2
  by_cases qc : B≤c
  · rw [Nat.add_comm,Nat.mul_comm b c]
    exact big c a d b qc third (by omega) (by omega) r2
  by_cases qd : B≤d
  · rw [Nat.mul_comm a d]
    exact big d b c a qd last (by omega) (by omega) (by omega)
  by_cases high : r+B≤a+d
  · exact (lowerProduct (x:=a) (y:=d) (by omega) (by omega) high).trans (Nat.le_add_right _ _)
  exact (lowerProduct (x:=b) (y:=c) (r:=r) (b:=B) (by omega) (by omega) (by omega)).trans
    (Nat.le_add_left _ _)

theorem arithmetic {a b c d s t : Nat} (lo : 10≤m) (hi : m≤15)
    (l : 6*m-1≤s) (r : 6*m-1≤t) (sum : s+t≤8*m+1+(a+b+c+d))
    (small : a≤2*m) (mid : b≤2*m) (third : c≤2*m) (last : d≤2*m)
    (r1 : a+b≤sideLimit m s) (r2 : c+d≤sideLimit m s)
    (c1 : a+c≤sideLimit m t) (c2 : b+d≤sideLimit m t) :
    missingFloor m s t≤a*d+b*c := by
  have st : charge m s t+weight m≤2*m-1 := by unfold charge weight;split_ifs <;>omega
  have amt : charge m s t+weight m+2*m≤a+b+c+d := by unfold charge weight;split_ifs <;>omega
  have space : max (sideLimit m s) (sideLimit m t)+charge m s t≤a+b+c+d := by
    unfold sideLimit charge
    split_ifs <;>omega
  exact arithmeticAux st (by omega) amt space small mid third last
    (r1.trans (le_max_left _ _)) (r2.trans (le_max_left _ _)) (c1.trans (le_max_right _ _))
    (c2.trans (le_max_right _ _))

theorem count (lo : 10≤m) (hi : m≤15) (cd : c≠d) (no : ¬MonochromaticCycle (2*m+1) colour)
    (P : Cut (colourGraph colour sym c)) (Q : Cut (colourGraph colour sym d)) :
    missingFloor m (P.a.card+P.b.card) (Q.a.card+Q.b.card)≤(P.a∩Q.a).card*(P.b∩Q.b).card+(P.a∩Q.b).card*(P.b∩Q.a).card := by
  have width (S T R : Finset (V m)) (sep : Disjoint T R) :
      (S∩T).card+(S∩R).card=(S∩(T∪R)).card := by
    have union : S∩(T∪R)=(S∩T)∪(S∩R) := by ext x;simp [and_or_left]
    rw [union,Finset.card_union_of_disjoint
      (sep.mono Finset.inter_subset_right Finset.inter_subset_right)]
  have p1:=width P.a Q.a Q.b Q.apart
  have p2:=width P.b Q.a Q.b Q.apart
  have q1:=width Q.a P.a P.b P.apart
  have q2:=width Q.b P.a P.b P.apart
  have all:=width (Q.a∪Q.b) P.a P.b P.apart
  rw [Finset.inter_comm _ P.a,Finset.inter_comm _ P.b] at all q1 q2
  have limitL : (P.a∩(Q.a∪Q.b)).card≤sideLimit m (P.a.card+P.b.card) := (Finset.card_le_card Finset.inter_subset_left).trans P.small
  have limitR : (P.b∩(Q.a∪Q.b)).card≤sideLimit m (P.a.card+P.b.card) := (Finset.card_le_card Finset.inter_subset_left).trans P.thin
  have limitA : (Q.a∩(P.a∪P.b)).card≤sideLimit m (Q.a.card+Q.b.card) := (Finset.card_le_card Finset.inter_subset_left).trans Q.small
  have limitB : (Q.b∩(P.a∪P.b)).card≤sideLimit m (Q.a.card+Q.b.card) := (Finset.card_le_card Finset.inter_subset_left).trans Q.thin
  have amount:=Finset.card_union_add_card_inter (Q.a∪Q.b) (P.a∪P.b)
  rw [Finset.card_union_of_disjoint P.apart,Finset.card_union_of_disjoint Q.apart] at amount
  have whole : ((Q.a∪Q.b)∪(P.a∪P.b)).card≤8*m+1:=by simpa [V] using Finset.card_le_univ ((Q.a∪Q.b)∪(P.a∪P.b))
  have first:=P.lower
  have second:=Q.lower
  exact arithmetic lo hi first second (by omega) (cell lo cd no P.left Q.left) (cell lo cd no P.left Q.right)
    (cell lo cd no P.right Q.left) (cell lo cd no P.right Q.right) (by omega) (by omega) (by omega) (by omega)

theorem incompatible (lo : 10≤m) (hi : m≤15) (cd : c≠d) (no : ¬MonochromaticCycle (2*m+1) colour)
    (P : Cut (colourGraph colour sym c)) (Q : Cut (colourGraph colour sym d))
    (high : need m≤(colourGraph colour sym c).edgeCount+(colourGraph colour sym d).edgeCount) : False := by
  classical
  let X:=(P.a∩Q.a) ×ˢ (P.b∩Q.b)
  let Y:=(P.a∩Q.b) ×ˢ (P.b∩Q.a)
  let D:=X∪Y
  have sep : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    exact fun _ h k=>Finset.disjoint_left.mp Q.apart (Finset.mem_inter.mp (Finset.mem_product.mp h).1).2
      (Finset.mem_inter.mp (Finset.mem_product.mp k).1).2
  have many : missingFloor m (P.a.card+P.b.card) (Q.a.card+Q.b.card)≤D.card := by
    unfold D X Y
    rw [Finset.card_union_of_disjoint sep,Finset.card_product,Finset.card_product]
    exact count lo hi cd no P Q
  let Z:=missing (colourGraph colour sym c) P.a P.b
  let W:=missing (colourGraph colour sym d) Q.a Q.b
  let embed (e : V m×V m) := if e.1∈Q.a then e else e.swap
  have coords {e} (h : e∈D) : (e.1∈P.a ∧ e.2∈P.b) ∧
      (embed e).1∈Q.a ∧ (embed e).2∈Q.b := by
    rcases Finset.mem_union.mp h with hx|hy
    · obtain ⟨u,v⟩:=Finset.mem_product.mp hx
      obtain ⟨p,q⟩:=Finset.mem_inter.mp u
      obtain ⟨p',q'⟩:=Finset.mem_inter.mp v
      simpa [embed,q] using (show (e.1∈P.a ∧ e.2∈P.b) ∧ e.1∈Q.a ∧ e.2∈Q.b from ⟨⟨p,p'⟩,q,q'⟩)
    obtain ⟨u,v⟩:=Finset.mem_product.mp hy
    obtain ⟨p,q⟩:=Finset.mem_inter.mp u
    obtain ⟨p',q'⟩:=Finset.mem_inter.mp v
    have ne:e.1∉Q.a:=fun h=>Finset.disjoint_left.mp Q.apart h q
    simpa [embed,ne] using (show (e.1∈P.a ∧ e.2∈P.b) ∧ e.2∈Q.a ∧ e.1∈Q.b from ⟨⟨p,p'⟩,q',q⟩)
  have inv (e) (h:e∈D) :
      (if (embed e).1∈P.a then embed e else (embed e).swap)=e := by
    obtain ⟨⟨p,p'⟩,_⟩:=coords h
    have neg:e.2∉P.a:=fun z=>Finset.disjoint_left.mp P.apart z p'
    unfold embed;split <;>simp [neg]
  have inj : Set.InjOn embed (↑(D \ Z)) := by
    intro e he u hu eq
    have y:=inv e (Finset.mem_sdiff.mp he).1
    rw [eq] at y
    exact y.symm.trans (inv u (Finset.mem_sdiff.mp hu).1)
  have sub : (D \ Z).image embed⊆W := by
    intro z hz
    obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨old,clear⟩:=Finset.mem_sdiff.mp he
    obtain ⟨p,q⟩:=coords old
    have red : (colourGraph colour sym c).Adj e.1 e.2 := by
      by_contra bad
      exact clear (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr p,bad⟩)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr q,?_⟩
    intro other
    have green : (colourGraph colour sym d).Adj e.1 e.2 := by
      unfold embed at other;split at other
      · exact other
      exact (colourGraph colour sym d).symmetric other
    exact cd (red.2.symm.trans green.2)
  have countE:=Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj] at countE
  have budget:=Finset.card_sdiff_add_card_inter D Z
  have inZ : (D∩Z).card≤Z.card:=Finset.card_le_card Finset.inter_subset_right
  have pc : (colourGraph colour sym c).edgeCount+Z.card≤edgeLimit m (P.a.card+P.b.card):=P.budget
  have qc : (colourGraph colour sym d).edgeCount+W.card≤edgeLimit m (Q.a.card+Q.b.card):=Q.budget
  have threshold := enough lo hi (P.a.card+P.b.card) (Q.a.card+Q.b.card)
  omega

#print axioms exact_count
#print axioms incompatible
end Erdos556External.OddWidePair

namespace Erdos556External.OddWideFee
open Erdos556 RamseyC9 OddWideShore OddWidePair ExteriorBlockReduction
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 16384
variable {m : Nat} {G : Graph (8*m+1)} {A B E : Finset (V m)} {f : V m→V m}
private def fibre (E : Finset (V m)) (f : V m→V m) (x : V m) := E.filter (fun y=>f y=f x)

section
variable (F : Frame G A B E f)
include F

theorem single (ha : 3*m+1≤A.card) (hb : 3*m+1≤B.card) : False := by
  have l:=avoid F A (E.filter (fun x=>f x∉A)) (Finset.Subset.refl _)
    (Finset.filter_subset _ _) (fun x h=>(Finset.mem_filter.mp h).2) (by omega)
  have r:=avoid (flip F) B (E.filter (fun x=>f x∉B)) (Finset.Subset.refl _)
    (Finset.filter_subset _ _) (fun x h=>(Finset.mem_filter.mp h).2) (by omega)
  have both : E⊆(E.filter (fun x=>f x∉A))∪(E.filter (fun x=>f x∉B)) := by
    intro x hx
    by_cases h:f x∈A
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,Finset.disjoint_left.mp F.sep h⟩)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,h⟩)
  have eq:=F.total
  have fee:=(Finset.card_le_card both).trans (Finset.card_union_le _ _)
  omega

theorem one (large : 3*m+2≤A.card) (x) : (fibre E f x).card≤m-1 := by
  let U:=A.erase (f x)
  let W:=E.filter (fun y=>f y=f x)
  have count : 3*m+1≤U.card := by
    by_cases h:f x∈A
    · rw [show U=A.erase (f x) by rfl,Finset.card_erase_of_mem h];omega
    rw [show U=A.erase (f x) by rfl,Finset.erase_eq_of_notMem h];omega
  have limit:=avoid F U W (Finset.erase_subset _ _) (Finset.filter_subset _ _)
    (fun y hy h=>(Finset.mem_erase.mp h).1 (Finset.mem_filter.mp hy).2) count
  change W.card≤m-1
  omega

theorem degree_fibre (x) (hx : x∈E) :
    G.degreeIn E.toList x+1≤(fibre E f x).card := by
  let W:=E.filter (fun y=>f y=f x)
  change _ ≤W.card
  let D:=E.filter (fun y=>G.Adj x y)
  have inW : insert x D⊆W := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hit
    · exact Finset.mem_filter.mpr ⟨hx,rfl⟩
    obtain ⟨member,link⟩:=Finset.mem_filter.mp hit
    exact Finset.mem_filter.mpr ⟨member,(F.anchored x hx _ member link).symm⟩
  have total:=Finset.card_le_card inW
  have miss : x∉D:=fun h=>G.loopless x (Finset.mem_filter.mp h).2
  rw [Finset.card_insert_of_notMem miss] at total
  have exactDegree : D.card=G.degreeIn E.toList x := by
    have fact : (E.toList.toFinset.filter (fun y=>G.Adj x y)).card=G.degreeIn E.toList x :=
      E.nodup_toList.card_eq_countP
    rwa [Finset.toList_toFinset] at fact
  omega

theorem two (large : 3*m+3≤A.card) (x y) (ne : f y≠f x) :
    (fibre E f x).card+(fibre E f y).card≤m-1 := by
  let U:=(A.erase (f x)).erase (f y)
  have count : 3*m+1≤U.card := by
    have erase (S : Finset (V m)) (v) : S.card≤(S.erase v).card+1 := by
      by_cases h:v∈S
      · rw [Finset.card_erase_of_mem h];omega
      rw [Finset.erase_eq_of_notMem h];omega
    have a:=erase A (f x)
    have b:=erase (A.erase (f x)) (f y)
    unfold U;omega
  have sep : Disjoint (fibre E f x) (fibre E f y) := by
    apply Finset.disjoint_left.mpr
    intro z hx hy
    exact ne ((Finset.mem_filter.mp hy).2.symm.trans (Finset.mem_filter.mp hx).2)
  have hit:=avoid F U (fibre E f x∪fibre E f y)
    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) (by
      intro z hz mem
      rcases Finset.mem_union.mp hz with left|right
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp mem).2).1 (Finset.mem_filter.mp left).2
      exact (Finset.mem_erase.mp mem).1 (Finset.mem_filter.mp right).2) count
  rw [Finset.card_union_of_disjoint sep] at hit
  omega

theorem extra :
    G.edgeCount ≤ G.edgeCountIn (A∪B).toList + E.card + G.edgeCountIn E.toList := by
  let L:=(A∪B).toList
  let R:=E.toList
  have part : (L++R).Perm (List.finRange (8*m+1)) := by
    have nd : (L++R).Nodup := List.nodup_append.mpr
      ⟨Finset.nodup_toList _,Finset.nodup_toList _,fun x hx y hy e=>
        Finset.disjoint_left.mp F.off (Finset.mem_toList.mp hx) (e.symm ▸ Finset.mem_toList.mp hy)⟩
    have size : (L++R).length=(List.finRange (8*m+1)).length := by
      simp only [L,R,List.length_append,Finset.length_toList,Finset.card_union_of_disjoint F.sep,
        List.length_finRange];exact F.total
    apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange _)).mpr
    intro x
    refine ⟨fun _=>List.mem_finRange _,?_⟩
    intro _
    by_contra out
    have bigger:=(List.nodup_cons.mpr ⟨out,nd⟩).length_le_of_subset
      (show x::(L++R)⊆List.finRange (8*m+1) from fun _ _=>List.mem_finRange _)
    rw [List.length_cons] at bigger
    omega
  have small : ∀ x∈R,G.degreeIn L x≤1 := by
    intro x hx
    apply CutEdgeBudget.simple_degree_le_one G L (Finset.nodup_toList _)
    intro a ha b hb left right
    exact (F.touch _ (Finset.mem_toList.mp hx) _ (Finset.mem_toList.mp ha) left).trans
      (F.touch _ (Finset.mem_toList.mp hx) _ (Finset.mem_toList.mp hb) right).symm
  have cross:=CutEdgeBudget.row_sum_le R (G.degreeIn L) 1 small
  have eq:=G.edgeCountIn_perm part
  rw [Graph.edgeCountIn_finRange,Graph.edgeCountIn_append,CutEdgeBudget.cross_symmetric] at eq
  change G.edgeCountIn L+G.edgeCountIn R+(R.map (G.degreeIn L)).sum=G.edgeCount at eq
  change G.edgeCount≤G.edgeCountIn L+E.card+G.edgeCountIn R
  rw [show R.length=E.card from Finset.length_toList _,Nat.mul_one] at cross
  omega

theorem crude (large : 3*m+2≤A.card) : 2*G.edgeCountIn E.toList≤E.card*(m-2) := by
  rw [←G.degree_sum]
  have upper:=CutEdgeBudget.row_sum_le E.toList (G.degreeIn E.toList) (m-2) (by
    intro x hx
    have h:=degree_fibre F x (Finset.mem_toList.mp hx)
    have t:=one F large x
    omega)
  simpa only [Finset.length_toList,Nat.mul_comm] using upper

theorem sharp (large : 3*m+3≤A.card) (room : m≤E.card) :
    ∃ k,k≤m-2 ∧ 2*G.edgeCountIn E.toList≤k*(k-1)+(E.card-k)*(min k (m-1-k)-1) := by
  have stable:=F.stable A F.left
  obtain ⟨x,hx,best⟩ := Finset.exists_max_image E (fun x=>(fibre E f x).card)
    (Finset.card_pos.mp (by omega))
  let X:=fibre E f x
  let Y:=E \ X
  let k:=X.card
  have sub:X⊆E := Finset.filter_subset _ _
  have small:k≤m-1:=one F (by omega) x
  have second (y) (hy:y∈Y) : k+(fibre E f y).card≤m-1 := two F large x y
    (fun e=>(Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1,e⟩))
  have size:Y.card=E.card-k := Finset.card_sdiff_of_subset sub
  obtain ⟨z,hz⟩:=Finset.card_pos.mp (show 0<Y.card by omega)
  have s:=second z hz
  have g:=degree_fibre F z (Finset.mem_sdiff.mp hz).1
  refine ⟨k,by omega,?_⟩
  have row (y) (hy:y∈E) : G.degreeIn E.toList y+1≤k := (degree_fibre F y hy).trans (best y hy)
  have upper (S : Finset (V m)) (h : V m→Nat) (b : Nat) (ok : ∀ y∈S,h y≤b) :
      ∑ y∈S,h y≤S.card*b := by
    have bound : ∑ y∈S,h y≤∑ _∈S,b := Finset.sum_le_sum ok
    rwa [Finset.sum_const,smul_eq_mul] at bound
  have left:=(upper X (G.degreeIn E.toList) (k-1)
    (fun y hy=>by have h:=row y (sub hy);omega))
  have right:=(upper Y (G.degreeIn E.toList) (min k (m-1-k)-1) (by
    intro y hy
    have d:=degree_fibre F y (Finset.mem_sdiff.mp hy).1
    have e:=row y (Finset.mem_sdiff.mp hy).1
    have h:=second y hy
    omega))
  rw [size] at right
  rw [←G.degree_sum,←List.sum_toFinset _ E.nodup_toList,Finset.toList_toFinset,
    ←Finset.sum_sdiff sub,Nat.add_comm]
  exact Nat.add_le_add left right

end

def Limit (m : Nat) : Prop :=
  ∀ {G : Graph (8*m+1)} {A B E : Finset (V m)} {f : V m→V m},Frame G A B E f →
  A.card=3*m+1 → B.card=3*m → ¬ContainsExact G (2*m+1) →
  G.edgeCount≤G.edgeCountIn (A∪B).toList+(Nat.choose (2*m+1) 2-Nat.choose (m+1) 2)

def cost (m s : Nat) : Nat :=
  if 8*m+1-s≤2*m-1 then Nat.choose (8*m+1-s+1) 2 else
    Nat.choose (2*m) 2+Nat.choose (8*m+1-s-(2*m-1)+1) 2

private theorem prices : ∀ j : Fin 6, ∀ v : Fin 9,
    let m:=j.val+10
    let s:=6*m-1+v.val
    let r:=8*m+1-s
    let square:=s*s/4
    let high:=edgeLimit m s
    s≤Weak.ceiling m →
    (s≤6*m → square+cost m s≤high) ∧
    (s=6*m+1 → square+(Nat.choose (2*m+1) 2-Nat.choose (m+1) 2)≤high) ∧
    (s≤6*m+2 → square+r+r*(m-2)/2≤high) ∧
    (∀ k : Fin 14,k.val≤m-2 →
      square+r+(k.val*(k.val-1)+(r-k.val)*(min k.val (m-1-k.val)-1))/2≤high) := by decide +kernel

theorem cap (lo : 10≤m) (hi : m≤15) (lim : Limit m) (free : ¬ContainsExact G (2*m+1))
    (F : Frame G A B E f) (big : 6*m-1≤A.card+B.card)
    (costBound : G.edgeCount≤G.edgeCountIn (A∪B).toList+cost m (A.card+B.card)) :
    G.edgeCount+(missing G A B).card≤edgeLimit m (A.card+B.card) := by
  have total:=exact_count F.left F.right F.sep
  have high:=OddWideShore.order F lo hi
  have table:=prices ⟨m-10,by omega⟩ ⟨A.card+B.card-(6*m-1),by
    unfold Weak.ceiling at high;split_ifs at high <;>omega⟩
  dsimp only at table
  rw [show m-10+10=m by omega,show 6*m-1+(A.card+B.card-(6*m-1))=A.card+B.card by omega] at table
  have eq:=F.total
  rw [show 8*m+1-(A.card+B.card)=E.card by omega] at table
  obtain ⟨tiny,mid,low,top⟩:=table high
  have quarter:=BalancedCutProduct.product_cap A.card B.card
  by_cases h : A.card+B.card≤6*m
  · have :=tiny h
    omega
  have next:=extra F
  have room : m≤E.card := by unfold Weak.ceiling at high;split_ifs at high<;>omega
  by_cases a : 3*m+3≤A.card
  · obtain ⟨k,ok,bound⟩:=sharp F a room
    have enough:=top ⟨k,by omega⟩ ok
    dsimp only at enough
    omega
  by_cases b : 3*m+3≤B.card
  · obtain ⟨k,ok,bound⟩:=sharp (flip F) b room
    have enough:=top ⟨k,by omega⟩ ok
    dsimp only at enough
    omega
  have oneSide : A.card≤3*m ∨ B.card≤3*m :=
    or_iff_not_imp_left.mpr (fun left=>by
      by_contra right;exact single F (by omega) (by omega))
  have cheap:=low (by omega)
  by_cases a' : 3*m+2≤A.card
  · have := crude F a'
    omega
  by_cases b' : 3*m+2≤B.card
  · have := crude (flip F) b'
    omega
  have finite:=mid (by omega)
  rcases oneSide with left|right
  · have fee:=lim (flip F) (by omega) (by omega) free
    rw [Finset.union_comm] at fee
    omega
  have fee:=lim F (by omega) (by omega) free
  omega

theorem shores (F : Frame G A B E f)
    (costBound : G.edgeCount≤G.edgeCountIn (A∪B).toList+cost m (A.card+B.card))
    (dense : m=15 → 2399≤G.edgeCount) :
    A.card≤sideLimit m (A.card+B.card) ∧ B.card≤sideLimit m (A.card+B.card) := by
  have left:=F.stable _ F.left
  have right:=F.stable _ F.right
  unfold sideLimit
  split
  · next z =>
      obtain ⟨rfl,ord⟩:=z
      have need:=dense rfl
      rw [ord,show cost 15 90=438 by decide] at costBound
      have eq:=exact_count F.left F.right F.sep
      constructor
      · by_contra! bad
        rw [show A.card=56 by omega, show B.card=34 by omega] at eq
        omega
      by_contra! bad
      rw [show A.card=34 by omega, show B.card=56 by omega] at eq
      omega
  exact ⟨left,right⟩

#print axioms sharp
#print axioms cap
#print axioms shores
end Erdos556External.OddWideFee

namespace Erdos556External.OddWideProfile
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 32768

private def floors : Nat → Array Nat
  | 10 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 17, 17, 17, 17, 18, 18, 18, 18, 19, 19, 19, 19, 20, 20, 20, 20, 21, 21, 21, 21]
  | 11 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 21, 18, 18, 16, 17, 17, 17, 17, 18, 18, 18, 18, 19, 19, 20, 20, 21, 21, 21, 21, 21, 23, 23, 23, 22, 22, 22, 22, 23, 23, 23, 23]
  | 12 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 25, 17, 18, 18, 18, 18, 19, 19, 19, 19, 20, 20, 20, 21, 22, 22, 22, 22, 22, 22, 22, 25, 24, 23, 23, 23, 24, 24, 24, 24, 25, 25, 25, 25]
  | 13 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 23, 20, 20, 20, 21, 21, 21, 21, 22, 22, 22, 23, 23, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 26, 26, 26, 26, 27, 27, 27, 27, 28, 28, 28, 28]
  | 14 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 22, 29, 21, 21, 22, 22, 22, 22, 23, 23, 23, 23, 24, 24, 24, 24, 25, 25, 25, 25, 26, 26, 26, 26, 27, 27, 27, 27, 28, 28, 28, 28, 29, 29, 29, 29, 30, 30, 30, 30]
  | 15 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 22, 22, 22, 31, 23, 23, 23, 23, 24, 24, 24, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 29, 29, 29, 29, 31, 30, 30, 30, 31, 31, 31, 31, 32, 32, 33, 34]
  | _ => #[]

private def caps : Nat → Array Nat
  | 10 => #[0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 191, 193, 196, 200, 205, 211, 218, 226, 235, 245, 256, 268, 281, 295, 310, 326, 343, 361, 380, 400, 414, 428, 442, 456, 470, 484, 498, 512, 526, 540, 554, 568, 582, 596, 610, 624, 638, 653, 668, 683, 698, 714, 730, 746, 762, 779, 796, 813, 830, 848, 866, 884, 902, 921, 940, 959, 978, 998, 1018, 1038, 1058]
  | 11 => #[0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 232, 234, 237, 241, 246, 252, 259, 267, 276, 286, 297, 309, 322, 336, 351, 367, 384, 402, 421, 441, 462, 484, 501, 516, 531, 546, 561, 576, 591, 606, 621, 636, 651, 666, 681, 701, 718, 735, 750, 766, 782, 798, 814, 831, 848, 865, 882, 900, 918, 937, 956, 976, 996, 1016, 1036, 1056, 1078, 1100, 1122, 1143, 1164, 1185, 1206, 1228, 1250, 1272, 1294]
  | 12 => #[0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 277, 279, 282, 286, 291, 297, 304, 312, 321, 331, 342, 354, 367, 381, 396, 412, 429, 447, 466, 486, 507, 529, 552, 576, 592, 608, 624, 640, 656, 672, 688, 704, 720, 736, 752, 768, 784, 800, 816, 840, 856, 873, 890, 907, 924, 942, 960, 978, 996, 1015, 1034, 1053, 1073, 1094, 1115, 1136, 1157, 1178, 1199, 1220, 1244, 1267, 1289, 1311, 1333, 1356, 1379, 1402, 1425, 1449, 1473, 1497, 1521]
  | 13 => #[0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 326, 328, 331, 335, 340, 346, 353, 361, 370, 380, 391, 403, 416, 430, 445, 461, 478, 496, 515, 535, 556, 578, 601, 625, 650, 676, 693, 710, 727, 744, 761, 778, 795, 812, 829, 846, 863, 880, 897, 915, 933, 951, 969, 991, 1010, 1029, 1048, 1068, 1088, 1108, 1128, 1149, 1170, 1191, 1213, 1235, 1258, 1281, 1304, 1327, 1350, 1373, 1396, 1420, 1444, 1468, 1492, 1517, 1542, 1567, 1592, 1618, 1644, 1670, 1696, 1723, 1750, 1777, 1804]
  | 14 => #[0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 379, 381, 384, 388, 393, 399, 406, 414, 423, 433, 444, 456, 469, 483, 498, 514, 531, 549, 568, 588, 609, 631, 654, 678, 703, 729, 756, 784, 804, 822, 840, 858, 876, 894, 912, 930, 948, 966, 984, 1002, 1020, 1039, 1058, 1077, 1096, 1117, 1145, 1165, 1185, 1206, 1227, 1248, 1269, 1291, 1313, 1335, 1357, 1380, 1403, 1426, 1449, 1473, 1497, 1521, 1545, 1570, 1595, 1620, 1645, 1671, 1697, 1723, 1749, 1776, 1803, 1830, 1857, 1885, 1913, 1941, 1969, 1998, 2027, 2056, 2085]
  | 15 => #[0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 436, 438, 441, 445, 450, 456, 463, 471, 480, 490, 501, 513, 526, 540, 555, 571, 588, 606, 625, 645, 666, 688, 711, 735, 760, 786, 813, 841, 870, 900, 919, 938, 957, 976, 995, 1014, 1033, 1052, 1071, 1090, 1109, 1128, 1147, 1167, 1187, 1207, 1227, 1248, 1269, 1290, 1320, 1342, 1364, 1386, 1408, 1431, 1454, 1477, 1502, 1528, 1554, 1580, 1606, 1632, 1658, 1684, 1710, 1736, 1762, 1788, 1814, 1841, 1868, 1895, 1922, 1950, 1978, 2006, 2034, 2064, 2093, 2122, 2151, 2181, 2211, 2241, 2271, 2302, 2333, 2365, 2398]
  | _ => #[]

def cap (m s : Nat) := ((caps m)[s]?).getD 0
def floor (m s : Nat) := ((floors m)[s]?).getD 0
def links (m : Nat) := if m=10 then 9 else if m≤13 then 10 else 11
def credit (m : Nat) := if m≤12 then 3 else 7
def volume (m : Nat) := if m=10 then 6 else 7
def quantity (d p : Nat) := (p+1)/2*((d-(p+2)/2)*(d-(p+2)/2))

variable {m : Nat}

theorem small (lo : 10≤m) (hi : m≤15) : ∀ s : Fin (4*m+1),
    cap m s.val=AdaptiveCutCaps.cap m 0 s.val := by
  have h : m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=14 ∨ m=15 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem step (lo : 10≤m) (hi : m≤15) : ∀ s : Fin (8*m+1),
    cap m s.val≤cap m (s.val+1) := by
  have h : m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=14 ∨ m=15 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem monotone (lo : 10≤m) (hi : m≤15) {a b : Nat}
    (le : a≤b) (high : b≤8*m+1) : cap m a≤cap m b := by
  induction b with
  | zero => exact le_of_eq (congrArg (cap m) (show a=0 by omega))
  | succ b ih =>
    by_cases eq : a=b+1
    · exact le_of_eq (congrArg (cap m) eq)
    exact (ih (by omega) (by omega)).trans (step lo hi ⟨b,by omega⟩)

theorem facts (lo : 10≤m) (hi : m≤15) {s : Nat} (low : 4*m+1≤s) (high : s≤8*m+1) :
    cap m s=cap m (s-1)+(floor m s-1) ∧ m+5≤floor m s ∧ s+credit m≤4*floor m s ∧
      s-3<3*(floor m s-3+1+volume m)+volume m := by
  have rows : ∀ j : Fin (8*m+2),4*m+1≤j.val →
      cap m j.val=cap m (j.val-1)+(floor m j.val-1) ∧ m+5≤floor m j.val ∧
      j.val+credit m≤4*floor m j.val ∧
      j.val-3<3*(floor m j.val-3+1+volume m)+volume m := by
    have h : m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=14 ∨ m=15 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  exact rows ⟨s,by omega⟩ low

private theorem areas10 :
    ∀ u : Fin (4*10+1), ∀ p : Fin (2*10),
      let s:=4*10+1+u.val
      s≤8*10-8 → 3≤p.val → p.val≤2*10-3 →
      s*s/4<cap 10 s+1+quantity (floor 10 s) p.val := by decide +kernel

private theorem areas11 :
    ∀ u : Fin (4*11+1), ∀ p : Fin (2*11),
      let s:=4*11+1+u.val
      s≤8*11-8 → 3≤p.val → p.val≤2*11-3 →
      s*s/4<cap 11 s+1+quantity (floor 11 s) p.val := by decide +kernel

private theorem areas12 :
    ∀ u : Fin (4*12+1), ∀ p : Fin (2*12),
      let s:=4*12+1+u.val
      s≤8*12-8 → 3≤p.val → p.val≤2*12-3 →
      s*s/4<cap 12 s+1+quantity (floor 12 s) p.val := by decide +kernel

private theorem areas13 :
    ∀ u : Fin (4*13+1), ∀ p : Fin (2*13),
      let s:=4*13+1+u.val
      s≤8*13-8 → 3≤p.val → p.val≤2*13-3 →
      s*s/4<cap 13 s+1+quantity (floor 13 s) p.val := by decide +kernel

private theorem areas14 :
    ∀ u : Fin (4*14+1), ∀ p : Fin (2*14),
      let s:=4*14+1+u.val
      s≤8*14-8 → 3≤p.val → p.val≤2*14-3 →
      s*s/4<cap 14 s+1+quantity (floor 14 s) p.val := by decide +kernel

private theorem areas15 :
    ∀ u : Fin (4*15+1), ∀ p : Fin (2*15),
      let s:=4*15+1+u.val
      s≤8*15-8 → 3≤p.val → p.val≤2*15-3 →
      s*s/4<cap 15 s+1+quantity (floor 15 s) p.val := by decide +kernel

private theorem areas (lo : 10≤m) (hi : m≤15) :
    ∀ u : Fin (4*m+1), ∀ p : Fin (2*m),
      let s:=4*m+1+u.val
      s≤8*m-8 → 3≤p.val → p.val≤2*m-3 →
      s*s/4<cap m s+1+quantity (floor m s) p.val := by
  have h : m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=14 ∨ m=15 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact areas10
  · exact areas11
  · exact areas12
  · exact areas13
  · exact areas14
  · exact areas15

theorem area (lo : 10≤m) (hi : m≤15) {s p : Nat} (low : 4*m+1≤s) (high : s≤8*m-8)
    (base : 3≤p) (top : p≤2*m-3) : s*s/4<cap m s+1+quantity (floor m s) p := by
  have h:=areas lo hi ⟨s-(4*m+1),by omega⟩ ⟨p,by omega⟩
  dsimp only at h
  rw [show 4*m+1+(s-(4*m+1))=s by omega] at h
  exact h high base top

private theorem costs10 :
    ∀ u : Fin (4*10+1), ∀ i : Fin (4*10+1),
      let s:=4*10+1+u.val
      let a:=i.val
      let t:=min (links 10-1) (s-2*a)
      2*a≤s → floor 10 s+1≤a+t →
      min (cap 10 (a+t)) (cap 10 a+a*t)+cap 10 (s-a)≤cap 10 s := by decide +kernel

private theorem costs11 :
    ∀ u : Fin (4*11+1), ∀ i : Fin (4*11+1),
      let s:=4*11+1+u.val
      let a:=i.val
      let t:=min (links 11-1) (s-2*a)
      2*a≤s → floor 11 s+1≤a+t →
      min (cap 11 (a+t)) (cap 11 a+a*t)+cap 11 (s-a)≤cap 11 s := by decide +kernel

private theorem costs12 :
    ∀ u : Fin (4*12+1), ∀ i : Fin (4*12+1),
      let s:=4*12+1+u.val
      let a:=i.val
      let t:=min (links 12-1) (s-2*a)
      2*a≤s → floor 12 s+1≤a+t →
      min (cap 12 (a+t)) (cap 12 a+a*t)+cap 12 (s-a)≤cap 12 s := by decide +kernel

private theorem costs13 :
    ∀ u : Fin (4*13+1), ∀ i : Fin (4*13+1),
      let s:=4*13+1+u.val
      let a:=i.val
      let t:=min (links 13-1) (s-2*a)
      2*a≤s → floor 13 s+1≤a+t →
      min (cap 13 (a+t)) (cap 13 a+a*t)+cap 13 (s-a)≤cap 13 s := by decide +kernel

private theorem costs14 :
    ∀ u : Fin (4*14+1), ∀ i : Fin (4*14+1),
      let s:=4*14+1+u.val
      let a:=i.val
      let t:=min (links 14-1) (s-2*a)
      2*a≤s → floor 14 s+1≤a+t →
      min (cap 14 (a+t)) (cap 14 a+a*t)+cap 14 (s-a)≤cap 14 s := by decide +kernel

private theorem costs15 :
    ∀ u : Fin (4*15+1), ∀ i : Fin (4*15+1),
      let s:=4*15+1+u.val
      let a:=i.val
      let t:=min (links 15-1) (s-2*a)
      2*a≤s → floor 15 s+1≤a+t →
      min (cap 15 (a+t)) (cap 15 a+a*t)+cap 15 (s-a)≤cap 15 s := by decide +kernel

private theorem costs (lo : 10≤m) (hi : m≤15) :
    ∀ u : Fin (4*m+1), ∀ i : Fin (4*m+1),
      let s:=4*m+1+u.val
      let a:=i.val
      let t:=min (links m-1) (s-2*a)
      2*a≤s → floor m s+1≤a+t →
      min (cap m (a+t)) (cap m a+a*t)+cap m (s-a)≤cap m s := by
  have h : m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=14 ∨ m=15 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact costs10
  · exact costs11
  · exact costs12
  · exact costs13
  · exact costs14
  · exact costs15

theorem cut (lo : 10≤m) (hi : m≤15) {s t a : Nat}
    (low : 4*m+1≤s) (high : s≤8*m+1) (few : t<links m)
    (less : 2*a+t≤s) (stock : floor m s+1≤a+t) :
    min (cap m (a+t)) (cap m a+a*t)+cap m (s-a)≤cap m s := by
  let v:=min (links m-1) (s-2*a)
  have larger : t≤v := by unfold v;omega
  have outer : a+v≤8*m+1 := by unfold v;omega
  have due:=costs lo hi ⟨s-(4*m+1),by omega⟩ ⟨a,by omega⟩
  dsimp only at due
  rw [show 4*m+1+(s-(4*m+1))=s by omega] at due
  have final := due (by omega) (by change floor m s+1≤a+v;omega)
  exact (Nat.add_le_add_right
    (min_le_min (monotone lo hi (Nat.add_le_add_left larger a) outer)
      (Nat.add_le_add_left (Nat.mul_le_mul_left a larger) _)) _).trans final

#print axioms small
#print axioms facts
#print axioms area
#print axioms cut
end Erdos556External.OddWideProfile
