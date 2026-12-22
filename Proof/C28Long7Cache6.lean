module
import all C28LongNumeric
import all C28LongCover
import all C28Q7Pressure

namespace Erdos556External.TeamC28Long7
open C28LongRuleData C28LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

private def r218 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,5),31767802896⟩,⟨(2,6),31516144656⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,4),1985229328,2,4⟩,⟨(3,5),1985229328,3,5⟩,⟨(3,6),1985229328,3,6⟩],[⟨(2,4),(3,5),2,508302754320⟩,⟨(2,4),(3,6),2,504276222480⟩,⟨(3,5),(3,6),1,31830070288⟩]⟩]⟩
private theorem ready218 : r218.valid (C28ChordBounds.chord 10141436916173501534767863300098)=true :=
  C28LongCover.complete r218 (C28ChordBounds.chord 10141436916173501534767863300098) (by decide +kernel) (C28LongCover.check_sound r218 (by decide +kernel))
theorem value218 : Target.{u} 7 10141436916173501534767863300098 10141436919715294412074534043878 :=
  C28LongNumeric.leaf r218 (by decide) (by decide) ready218 (by decide +kernel) (by decide +kernel)
private def r219 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(2,5),31767802896⟩,⟨(2,6),31811916816⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814136336⟩,⟨(5,6),31815119376⟩],[⟨[⟨(3,5),1985229328,3,5⟩,⟨(3,6),1985229328,3,6⟩],[⟨(3,5),(3,6),1,31830070288⟩]⟩]⟩
private theorem ready219 : r219.valid (C28ChordBounds.chord 10141282173668599869432755650562)=true :=
  C28LongCover.complete r219 (C28ChordBounds.chord 10141282173668599869432755650562) (by decide +kernel) (C28LongCover.check_sound r219 (by decide +kernel))
theorem value219 : Target.{u} 7 10141282173668599869432755650562 10141436919715303418724032970982 :=
  C28LongNumeric.leaf r219 (by decide) (by decide) ready219 (by decide +kernel) (by decide +kernel)
private def r220 : Rule 7 := ⟨1,1985229328,5,410400,0,6,[⟨(0,2),31762682496⟩,⟨(0,3),31763538816⟩,⟨(0,4),31762551936⟩,⟨(0,6),30622832256⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(2,6),30742492176⟩,⟨(3,4),31764001296⟩,⟨(3,6),30660776976⟩,⟨(4,6),31814136336⟩],[]⟩
private theorem ready220 : r220.valid (C28ChordBounds.chord 10141282173668599869982511464450)=true :=
  C28LongCover.complete r220 (C28ChordBounds.chord 10141282173668599869982511464450) (by decide +kernel) (C28LongCover.check_sound r220 (by decide +kernel))
theorem value220 : Target.{u} 7 10141282173668599869982511464450 10141436919715303419273788784870 :=
  C28LongNumeric.leaf r220 (by decide) (by decide) ready220 (by decide +kernel) (by decide +kernel)
private def r221 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩]⟩
private theorem ready221 : r221.valid (C28ChordBounds.chord 10141282173668590862233499861002)=true :=
  C28LongCover.complete r221 (C28ChordBounds.chord 10141282173668590862233499861002) (by decide +kernel) (C28LongCover.check_sound r221 (by decide +kernel))
theorem value221 : Target.{u} 7 10141282173668590862233499861002 10141282176029783111005016162510 :=
  C28LongNumeric.leaf r221 (by decide) (by decide) ready221 (by decide +kernel) (by decide +kernel)
private def r222 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready222 : r222.valid (C28ChordBounds.chord 10141436916173501534767862251530)=true :=
  C28LongCover.complete r222 (C28ChordBounds.chord 10141436916173501534767862251530) (by decide +kernel) (C28LongCover.check_sound r222 (by decide +kernel))
theorem value222 : Target.{u} 7 10141436916173501534767862251530 10141436918534693783539378553034 :=
  C28LongNumeric.leaf r222 (by decide) (by decide) ready222 (by decide +kernel) (by decide +kernel)
private def r223 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31763993136⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready223 : r223.valid (C28ChordBounds.chord 10141436916173501534767862251534)=true :=
  C28LongCover.complete r223 (C28ChordBounds.chord 10141436916173501534767862251534) (by decide +kernel) (C28LongCover.check_sound r223 (by decide +kernel))
theorem value223 : Target.{u} 7 10141436916173501534767862251534 10141436918534693783539378552910 :=
  C28LongNumeric.leaf r223 (by decide) (by decide) ready223 (by decide +kernel) (by decide +kernel)
theorem value224 : Target.{u} 7 10141436916173501534767862251662 10141436918534693783401939599566 :=
  C28LongNumeric.leaf r223 (by decide) (by decide) ready223 (by decide +kernel) (by decide +kernel)
private def r225 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31761582096⟩,⟨(1,6),31810802736⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready225 : r225.valid (C28ChordBounds.chord 10141436916173501534905301205006)=true :=
  C28LongCover.complete r225 (C28ChordBounds.chord 10141436916173501534905301205006) (by decide +kernel) (C28LongCover.check_sound r225 (by decide +kernel))
theorem value225 : Target.{u} 7 10141436916173501534905301205134 10141436918534684776340123812046 :=
  C28LongNumeric.leaf r225 (by decide) (by decide) ready225 (by decide +kernel) (by decide +kernel)
private def r227 : Rule 7 := ⟨1,1985229328,5,410401,1,6,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31761582096⟩,⟨(1,6),31191296016⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(2,6),31194513936⟩,⟨(3,4),31764001296⟩,⟨(3,6),31229227536⟩,⟨(4,6),31516275216⟩],[]⟩
private theorem ready227 : r227.valid (C28ChordBounds.chord 10141436918534693783539378552838)=true :=
  C28LongCover.complete r227 (C28ChordBounds.chord 10141436918534693783539378552838) (by decide +kernel) (C28LongCover.check_sound r227 (by decide +kernel))
theorem value227 : Target.{u} 7 10141436918534693783539378552974 10141436918534693783539378553038 :=
  C28LongNumeric.leaf r227 (by decide) (by decide) ready227 (by decide +kernel) (by decide +kernel)
theorem value245 : Target.{u} 7 10141436918534693784089134366734 10141436918534693784089134366798 :=
  C28LongNumeric.leaf r227 (by decide) (by decide) ready227 (by decide +kernel) (by decide +kernel)
theorem value251 : Target.{u} 7 10141436918534693784089134366862 10141436918534693784089134366926 :=
  C28LongNumeric.leaf r227 (by decide) (by decide) ready227 (by decide +kernel) (by decide +kernel)
theorem value306 : Target.{u} 7 10141436918534693784089134366766 10141436918534693784089134366894 :=
  C28LongNumeric.leaf r227 (by decide) (by decide) ready227 (by decide +kernel) (by decide +kernel)
private def r228 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩]⟩
private theorem ready228 : r228.valid (C28ChordBounds.chord 10141282173668590862783255674890)=true :=
  C28LongCover.complete r228 (C28ChordBounds.chord 10141282173668590862783255674890) (by decide +kernel) (C28LongCover.check_sound r228 (by decide +kernel))
theorem value228 : Target.{u} 7 10141282173668590862783255674890 10141282176029783111554771976394 :=
  C28LongNumeric.leaf r228 (by decide) (by decide) ready228 (by decide +kernel) (by decide +kernel)
theorem value270 : Target.{u} 7 10141282173668590862783255674922 10141282176029783111554771976298 :=
  C28LongNumeric.leaf r228 (by decide) (by decide) ready228 (by decide +kernel) (by decide +kernel)
theorem value271 : Target.{u} 7 10141282173668590862783255675050 10141282176029783111417333022954 :=
  C28LongNumeric.leaf r228 (by decide) (by decide) ready228 (by decide +kernel) (by decide +kernel)
private def r229 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31763993136⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩]⟩
private theorem ready229 : r229.valid (C28ChordBounds.chord 10141282173668590862783255674894)=true :=
  C28LongCover.complete r229 (C28ChordBounds.chord 10141282173668590862783255674894) (by decide +kernel) (C28LongCover.check_sound r229 (by decide +kernel))
theorem value229 : Target.{u} 7 10141282173668590862783255674894 10141282176029783111554771976270 :=
  C28LongNumeric.leaf r229 (by decide) (by decide) ready229 (by decide +kernel) (by decide +kernel)
theorem value230 : Target.{u} 7 10141282173668590862783255675022 10141282176029783111417333022926 :=
  C28LongNumeric.leaf r229 (by decide) (by decide) ready229 (by decide +kernel) (by decide +kernel)
theorem value275 : Target.{u} 7 10141282173668590862783255674926 10141282176029774104355517235310 :=
  C28LongNumeric.leaf r229 (by decide) (by decide) ready229 (by decide +kernel) (by decide +kernel)
theorem value276 : Target.{u} 7 10141282173668590862783255675054 10141282176029774104218078281966 :=
  C28LongNumeric.leaf r229 (by decide) (by decide) ready229 (by decide +kernel) (by decide +kernel)
private def r232 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31761582096⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814136336⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready232 : r232.valid (C28ChordBounds.chord 10141282173668599870119949369350)=true :=
  C28LongCover.complete r232 (C28ChordBounds.chord 10141282173668599870119949369350) (by decide +kernel) (C28LongCover.check_sound r232 (by decide +kernel))
theorem value232 : Target.{u} 7 10141282173668599870119949369486 10141282173668599870119949369550 :=
  C28LongNumeric.leaf r232 (by decide) (by decide) ready232 (by decide +kernel) (by decide +kernel)
private def r233 : Rule 7 := ⟨1,1985229328,5,410401,1,6,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31761582096⟩,⟨(1,6),31191296016⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(2,6),31194513936⟩,⟨(3,4),31764001296⟩,⟨(3,6),31229227536⟩,⟨(4,6),31814136336⟩],[]⟩
private theorem ready233 : r233.valid (C28ChordBounds.chord 10141282176029783111005016162310)=true :=
  C28LongCover.complete r233 (C28ChordBounds.chord 10141282176029783111005016162310) (by decide +kernel) (C28LongCover.check_sound r233 (by decide +kernel))
theorem value233 : Target.{u} 7 10141282176029783111554771976334 10141282176029783111554771976398 :=
  C28LongNumeric.leaf r233 (by decide) (by decide) ready233 (by decide +kernel) (by decide +kernel)
theorem value257 : Target.{u} 7 10141282176029783111005016162478 10141282176029783111005016162542 :=
  C28LongNumeric.leaf r233 (by decide) (by decide) ready233 (by decide +kernel) (by decide +kernel)
private def r234 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready234 : r234.valid (C28ChordBounds.chord 10141436916173501535317618065418)=true :=
  C28LongCover.complete r234 (C28ChordBounds.chord 10141436916173501535317618065418) (by decide +kernel) (C28LongCover.check_sound r234 (by decide +kernel))
theorem value234 : Target.{u} 7 10141436916173501535317618065418 10141436918534693784089134366794 :=
  C28LongNumeric.leaf r234 (by decide) (by decide) ready234 (by decide +kernel) (by decide +kernel)
theorem value235 : Target.{u} 7 10141436916173501535317618065546 10141436918534693783951695413450 :=
  C28LongNumeric.leaf r234 (by decide) (by decide) ready234 (by decide +kernel) (by decide +kernel)
theorem value285 : Target.{u} 7 10141436916173501535317618065450 10141436918534693783951695413354 :=
  C28LongNumeric.leaf r234 (by decide) (by decide) ready234 (by decide +kernel) (by decide +kernel)
theorem value289 : Target.{u} 7 10141436916173501535317618065578 10141436918534684776752440672490 :=
  C28LongNumeric.leaf r234 (by decide) (by decide) ready234 (by decide +kernel) (by decide +kernel)
private def r238 : Rule 7 := ⟨1,1985229328,5,410401,1,6,[⟨(1,2),31763671056⟩,⟨(1,4),31761582096⟩,⟨(1,6),31191296016⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(2,6),31194513936⟩,⟨(3,4),31764001296⟩,⟨(3,6),31229227536⟩,⟨(4,6),31516275216⟩],[⟨[⟨(1,3),1985229328,1,3⟩],[]⟩]⟩
private theorem ready238 : r238.valid (C28ChordBounds.chord 10141436918534693783539378552834)=true :=
  C28LongCover.complete r238 (C28ChordBounds.chord 10141436918534693783539378552834) (by decide +kernel) (C28LongCover.check_sound r238 (by decide +kernel))
theorem value238 : Target.{u} 7 10141436918534693784089134366858 10141436918534693784089134366922 :=
  C28LongNumeric.leaf r238 (by decide) (by decide) ready238 (by decide +kernel) (by decide +kernel)
theorem value262 : Target.{u} 7 10141436918534693783539378553002 10141436918534693783539378553066 :=
  C28LongNumeric.leaf r238 (by decide) (by decide) ready238 (by decide +kernel) (by decide +kernel)
theorem value288 : Target.{u} 7 10141436918534693784089134366762 10141436918534693784089134366826 :=
  C28LongNumeric.leaf r238 (by decide) (by decide) ready238 (by decide +kernel) (by decide +kernel)
theorem value294 : Target.{u} 7 10141436918534693784089134366890 10141436918534693784089134366890 :=
  C28LongNumeric.leaf r238 (by decide) (by decide) ready238 (by decide +kernel) (by decide +kernel)
private def r239 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31763993136⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready239 : r239.valid (C28ChordBounds.chord 10141436916173501535317618065422)=true :=
  C28LongCover.complete r239 (C28ChordBounds.chord 10141436916173501535317618065422) (by decide +kernel) (C28LongCover.check_sound r239 (by decide +kernel))
theorem value239 : Target.{u} 7 10141436916173501535317618065422 10141436918534693783951695413326 :=
  C28LongNumeric.leaf r239 (by decide) (by decide) ready239 (by decide +kernel) (by decide +kernel)
theorem value240 : Target.{u} 7 10141436916173501535317618065550 10141436918534684776752440672462 :=
  C28LongNumeric.leaf r239 (by decide) (by decide) ready239 (by decide +kernel) (by decide +kernel)
theorem value298 : Target.{u} 7 10141436916173501535317618065454 10141436918534684776752440672366 :=
  C28LongNumeric.leaf r239 (by decide) (by decide) ready239 (by decide +kernel) (by decide +kernel)
theorem value299 : Target.{u} 7 10141436916173501535317618065582 10141436918534684776752440672430 :=
  C28LongNumeric.leaf r239 (by decide) (by decide) ready239 (by decide +kernel) (by decide +kernel)
private def r242 : Rule 7 := ⟨1,1985229328,5,410401,1,6,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31762710816⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(2,6),31194513936⟩,⟨(3,4),31764001296⟩,⟨(3,6),31229227536⟩,⟨(4,6),31516275216⟩],[]⟩
private theorem ready242 : r242.valid (C28ChordBounds.chord 10141436918534693783951695413254)=true :=
  C28LongCover.complete r242 (C28ChordBounds.chord 10141436918534693783951695413254) (by decide +kernel) (C28LongCover.check_sound r242 (by decide +kernel))
theorem value242 : Target.{u} 7 10141436918534693783951695413390 10141436918534693783951695413454 :=
  C28LongNumeric.leaf r242 (by decide) (by decide) ready242 (by decide +kernel) (by decide +kernel)
theorem value303 : Target.{u} 7 10141436918534693783951695413294 10141436918534693783951695413486 :=
  C28LongNumeric.leaf r242 (by decide) (by decide) ready242 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC28Long7
