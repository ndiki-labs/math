module
import all C28LongNumeric
import all C28LongCover
import all C28Q7Pressure

namespace Erdos556External.TeamC28Long7
open C28LongRuleData C28LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

private def r63 : Rule 7 := ⟨1,1985229328,4,25923,3,6,[⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),31229227536⟩,⟨(4,5),31767933456⟩,⟨(4,6),30370203216⟩,⟨(5,6),31815119376⟩],[]⟩
private theorem ready63 : r63.valid (C28ChordBounds.chord 10141282176029774103737050333218)=true :=
  C28LongCover.complete r63 (C28ChordBounds.chord 10141282176029774103737050333218) (by decide +kernel) (C28LongCover.check_sound r63 (by decide +kernel))
theorem value63 : Target.{u} 7 10141282176029774104286806147234 10141436918534684776821168537766 :=
  C28LongNumeric.leaf r63 (by decide) (by decide) ready63 (by decide +kernel) (by decide +kernel)
theorem value114 : Target.{u} 7 10141282176029774103874489286822 10141282176029774103874489286822 :=
  C28LongNumeric.leaf r63 (by decide) (by decide) ready63 (by decide +kernel) (by decide +kernel)
theorem value144 : Target.{u} 7 10141282176029774104424245100582 10141282176029774104424245100582 :=
  C28LongNumeric.leaf r63 (by decide) (by decide) ready63 (by decide +kernel) (by decide +kernel)
theorem value196 : Target.{u} 7 10141282176029774104424245100706 10141282176029774104424245100710 :=
  C28LongNumeric.leaf r63 (by decide) (by decide) ready63 (by decide +kernel) (by decide +kernel)
private def r68 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(0,5),31694472576⟩,⟨(1,2),31763671056⟩,⟨(2,3),31763694096⟩,⟨(2,7),32249239056⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(4,7),1985229328,4,7⟩],[⟨(0,3),(4,7),2,520855036800⟩]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩]⟩
private theorem ready68 : r68.valid (C28ChordBounds.chord 10141282173668590862233504055298)=true :=
  C28LongCover.complete r68 (C28ChordBounds.chord 10141282173668590862233504055298) (by decide +kernel) (C28LongCover.check_sound r68 (by decide +kernel))
theorem value68 : Target.{u} 7 10141282173668590862233504055298 10141282177210374732134757433538 :=
  C28LongNumeric.leaf r68 (by decide) (by decide) ready68 (by decide +kernel) (by decide +kernel)
private def r69 : Rule 7 := ⟨1,1980904528,5,274960,0,4,[⟨(0,5),31694472576⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(0,3),(2,4),1,31764063104⟩]⟩,⟨[⟨(0,4),1980904528,0,2⟩,⟨(2,5),1985229328,2,5⟩],[⟨(0,4),(2,5),1,31768851584⟩]⟩,⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready69 : r69.valid (C28ChordBounds.chord 10141282173668590862233504055330)=true :=
  C28LongCover.complete r69 (C28ChordBounds.chord 10141282173668590862233504055330) (by decide +kernel) (C28LongCover.check_sound r69 (by decide +kernel))
theorem value69 : Target.{u} 7 10141282173668590862233504055330 10141282177210374732134757433570 :=
  C28LongNumeric.leaf r69 (by decide) (by decide) ready69 (by decide +kernel) (by decide +kernel)
private def r70 : Rule 7 := ⟨1,1985229328,5,484675,3,7,[⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,7),32264967696⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(3,6),1985229328,3,6⟩,⟨(4,7),1985229328,4,7⟩],[⟨(3,6),(4,7),2,520855499280⟩]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩]⟩
private theorem ready70 : r70.valid (C28ChordBounds.chord 10141282173668590862302223532034)=true :=
  C28LongCover.complete r70 (C28ChordBounds.chord 10141282173668590862302223532034) (by decide +kernel) (C28LongCover.check_sound r70 (by decide +kernel))
theorem value70 : Target.{u} 7 10141282173668590862302223532034 10141282177210374732203476910306 :=
  C28LongNumeric.leaf r70 (by decide) (by decide) ready70 (by decide +kernel) (by decide +kernel)
private def r71 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,5),31700894496⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,4),1985229328,1,4⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,4),(2,5),2,508301625360⟩]⟩,⟨[⟨(2,4),1985229328,2,4⟩,⟨(3,5),1985229328,3,5⟩],[⟨(2,4),(3,5),2,508302754320⟩]⟩]⟩
private theorem ready71 : r71.valid (C28ChordBounds.chord 10141282173668590862233504055302)=true :=
  C28LongCover.complete r71 (C28ChordBounds.chord 10141282173668590862233504055302) (by decide +kernel) (C28LongCover.check_sound r71 (by decide +kernel))
theorem value71 : Target.{u} 7 10141282173668590862233504055302 10141282177210374732203476910310 :=
  C28LongNumeric.leaf r71 (by decide) (by decide) ready71 (by decide +kernel) (by decide +kernel)
private def r72 : Rule 7 := ⟨1,1985229328,5,410400,0,6,[⟨(0,4),31508804736⟩,⟨(0,6),31477339776⟩,⟨(2,3),31763694096⟩,⟨(2,6),31477368336⟩,⟨(3,4),31764001296⟩,⟨(4,6),31516275216⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(3,6),1985229328,3,6⟩],[⟨(0,2),(3,6),2,503645082240⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(0,3),(2,4),2,504141267840⟩]⟩]⟩
private theorem ready72 : r72.valid (C28ChordBounds.chord 10141436916173501534767866445826)=true :=
  C28LongCover.complete r72 (C28ChordBounds.chord 10141436916173501534767866445826) (by decide +kernel) (C28LongCover.check_sound r72 (by decide +kernel))
theorem value72 : Target.{u} 7 10141436916173501534767866445826 10141436919715285404737839300838 :=
  C28LongNumeric.leaf r72 (by decide) (by decide) ready72 (by decide +kernel) (by decide +kernel)
private def r73 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(2,3),31763694096⟩,⟨(2,5),31730270736⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,7),32285012496⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩]⟩
private theorem ready73 : r73.valid (C28ChordBounds.chord 10141282173668608876632009342978)=true :=
  C28LongCover.complete r73 (C28ChordBounds.chord 10141282173668608876632009342978) (by decide +kernel) (C28LongCover.check_sound r73 (by decide +kernel))
theorem value73 : Target.{u} 7 10141282173668608876632009342978 10141282174849209505098435920098 :=
  C28LongNumeric.leaf r73 (by decide) (by decide) ready73 (by decide +kernel) (by decide +kernel)
private def r74 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,5),31730270736⟩,⟨(3,4),31764001296⟩,⟨(3,6),31229227536⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,4),1985229328,2,4⟩,⟨(3,5),1985229328,3,5⟩],[⟨(2,4),(3,5),2,508302754320⟩]⟩,⟨[⟨(2,6),1951805968,2,4⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩],[]⟩]⟩
private theorem ready74 : r74.valid (C28ChordBounds.chord 10141282176029792118066831949826)=true :=
  C28LongCover.complete r74 (C28ChordBounds.chord 10141282176029792118066831949826) (by decide +kernel) (C28LongCover.check_sound r74 (by decide +kernel))
theorem value74 : Target.{u} 7 10141282176029792118066831949826 10141282177210392746533258526946 :=
  C28LongNumeric.leaf r74 (by decide) (by decide) ready74 (by decide +kernel) (by decide +kernel)
private def r75 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,5),31728097296⟩,⟨(2,3),31763694096⟩,⟨(2,5),31730270736⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,4),1985229328,1,4⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,4),(2,4),1,31728420880⟩]⟩]⟩
private theorem ready75 : r75.valid (C28ChordBounds.chord 10141282173668608876700728819714)=true :=
  C28LongCover.complete r75 (C28ChordBounds.chord 10141282173668608876700728819714) (by decide +kernel) (C28LongCover.check_sound r75 (by decide +kernel))
theorem value75 : Target.{u} 7 10141282173668608876700728819714 10141282177210392746601978003682 :=
  C28LongNumeric.leaf r75 (by decide) (by decide) ready75 (by decide +kernel) (by decide +kernel)
private def r76 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,4),31511052816⟩,⟨(2,5),31730270736⟩,⟨(2,6),31477629456⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩],[⟨[⟨(3,5),1985229328,3,5⟩],[]⟩,⟨[⟨(3,6),1985229328,3,6⟩],[]⟩]⟩
private theorem ready76 : r76.valid (C28ChordBounds.chord 10141436916173519549166371733506)=true :=
  C28LongCover.complete r76 (C28ChordBounds.chord 10141436916173519549166371733506) (by decide +kernel) (C28LongCover.check_sound r76 (by decide +kernel))
theorem value76 : Target.{u} 7 10141436916173519549166371733506 10141436919715303419136340394210 :=
  C28LongNumeric.leaf r76 (by decide) (by decide) ready76 (by decide +kernel) (by decide +kernel)
theorem value317 : Target.{u} 7 10141436916173519549166371733514 10141436918534711798487648043246 :=
  C28LongNumeric.leaf r76 (by decide) (by decide) ready76 (by decide +kernel) (by decide +kernel)
private def r77 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,5),31730270496⟩,⟨(2,3),31763694096⟩,⟨(2,5),31730270736⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,4),1985229328,1,4⟩,⟨(2,4),1985229328,2,4⟩,⟨(3,5),1985229328,3,5⟩],[⟨(1,4),(2,4),1,31728420880⟩,⟨(1,4),(3,5),2,508302754080⟩,⟨(2,4),(3,5),2,508302754320⟩]⟩]⟩
private theorem ready77 : r77.valid (C28ChordBounds.chord 10141282173668608876632009342982)=true :=
  C28LongCover.complete r77 (C28ChordBounds.chord 10141282173668608876632009342982) (by decide +kernel) (C28LongCover.check_sound r77 (by decide +kernel))
theorem value77 : Target.{u} 7 10141282173668608876632009342982 10141436919715303419136340394214 :=
  C28LongNumeric.leaf r77 (by decide) (by decide) ready77 (by decide +kernel) (by decide +kernel)
private def r78 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,4),30370321536⟩,⟨(1,2),31763671056⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(1,4),1985229328,1,4⟩,⟨(2,4),1985229328,2,4⟩],[⟨(0,3),(1,4),2,508224938880⟩,⟨(0,3),(2,4),2,486023717760⟩,⟨(1,4),(2,4),1,31728420880⟩]⟩]⟩
private theorem ready78 : r78.valid (C28ChordBounds.chord 10141282173668608876632017731586)=true :=
  C28LongCover.complete r78 (C28ChordBounds.chord 10141282173668608876632017731586) (by decide +kernel) (C28LongCover.check_sound r78 (by decide +kernel))
theorem value78 : Target.{u} 7 10141282173668608876632017731586 10141436919715303419136348782822 :=
  C28LongNumeric.leaf r78 (by decide) (by decide) ready78 (by decide +kernel) (by decide +kernel)
private def r79 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,4),31761582096⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(4,6),1985229328,4,6⟩],[⟨(0,3),(4,6),1,31830909824⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready79 : r79.valid (C28ChordBounds.chord 10141282173668590862370938814466)=true :=
  C28LongCover.complete r79 (C28ChordBounds.chord 10141282173668590862370938814466) (by decide +kernel) (C28LongCover.check_sound r79 (by decide +kernel))
theorem value79 : Target.{u} 7 10141282173668590862370938814466 10141436916173510542173283811398 :=
  C28LongNumeric.leaf r79 (by decide) (by decide) ready79 (by decide +kernel) (by decide +kernel)
theorem value90 : Target.{u} 7 10141282173668590862370938814594 10141436916173510542173283811522 :=
  C28LongNumeric.leaf r79 (by decide) (by decide) ready79 (by decide +kernel) (by decide +kernel)
private def r80 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,4),31761582096⟩,⟨(1,6),31191296016⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,6),31229227536⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(4,6),1985229328,4,6⟩],[⟨(0,3),(4,6),1,31830909824⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready80 : r80.valid (C28ChordBounds.chord 10141282176029774103805761421314)=true :=
  C28LongCover.complete r80 (C28ChordBounds.chord 10141282176029774103805761421314) (by decide +kernel) (C28LongCover.check_sound r80 (by decide +kernel))
theorem value80 : Target.{u} 7 10141282176029774103805761421314 10141436918534684776408851677254 :=
  C28LongNumeric.leaf r80 (by decide) (by decide) ready80 (by decide +kernel) (by decide +kernel)
theorem value87 : Target.{u} 7 10141282176029774103805761421346 10141436918534684776408851677222 :=
  C28LongNumeric.leaf r80 (by decide) (by decide) ready80 (by decide +kernel) (by decide +kernel)
theorem value95 : Target.{u} 7 10141282176029774103805761421442 10141436918534684776408851677318 :=
  C28LongNumeric.leaf r80 (by decide) (by decide) ready80 (by decide +kernel) (by decide +kernel)
theorem value111 : Target.{u} 7 10141282176029774103805761421474 10141436918534684776340132200614 :=
  C28LongNumeric.leaf r80 (by decide) (by decide) ready80 (by decide +kernel) (by decide +kernel)
theorem value123 : Target.{u} 7 10141282176029774104355517235202 10141436918534684776958607491078 :=
  C28LongNumeric.leaf r80 (by decide) (by decide) ready80 (by decide +kernel) (by decide +kernel)
theorem value141 : Target.{u} 7 10141282176029774104355517235234 10141436918534684776889888014374 :=
  C28LongNumeric.leaf r80 (by decide) (by decide) ready80 (by decide +kernel) (by decide +kernel)
theorem value161 : Target.{u} 7 10141282176029774104355517235330 10141436918534684776889888014470 :=
  C28LongNumeric.leaf r80 (by decide) (by decide) ready80 (by decide +kernel) (by decide +kernel)
theorem value191 : Target.{u} 7 10141282176029774104355517235362 10141436918534684776889879625894 :=
  C28LongNumeric.leaf r80 (by decide) (by decide) ready80 (by decide +kernel) (by decide +kernel)
private def r81 : Rule 7 := ⟨1,1985229328,5,410401,1,6,[⟨(1,2),31763671056⟩,⟨(1,4),31761582096⟩,⟨(1,6),31191296016⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(2,6),31194513936⟩,⟨(3,4),31764001296⟩,⟨(3,6),31229227536⟩,⟨(4,6),31814136336⟩],[⟨[⟨(1,3),1985229328,1,3⟩],[]⟩]⟩
private theorem ready81 : r81.valid (C28ChordBounds.chord 10141282176029783111005016162306)=true :=
  C28LongCover.complete r81 (C28ChordBounds.chord 10141282176029783111005016162306) (by decide +kernel) (C28LongCover.check_sound r81 (by decide +kernel))
theorem value81 : Target.{u} 7 10141282176029783111005016162306 10141436918534693783608106418246 :=
  C28LongNumeric.leaf r81 (by decide) (by decide) ready81 (by decide +kernel) (by decide +kernel)
theorem value89 : Target.{u} 7 10141282176029783111005016162338 10141436918534693783608106418278 :=
  C28LongNumeric.leaf r81 (by decide) (by decide) ready81 (by decide +kernel) (by decide +kernel)
theorem value97 : Target.{u} 7 10141282176029783111005016162434 10141436918534693783608106418374 :=
  C28LongNumeric.leaf r81 (by decide) (by decide) ready81 (by decide +kernel) (by decide +kernel)
theorem value117 : Target.{u} 7 10141282176029783111005016162466 10141436918534693783608106418406 :=
  C28LongNumeric.leaf r81 (by decide) (by decide) ready81 (by decide +kernel) (by decide +kernel)
theorem value125 : Target.{u} 7 10141282176029783111554771976194 10141436918534693784157862232134 :=
  C28LongNumeric.leaf r81 (by decide) (by decide) ready81 (by decide +kernel) (by decide +kernel)
theorem value147 : Target.{u} 7 10141282176029783111554771976226 10141436918534693784157862232166 :=
  C28LongNumeric.leaf r81 (by decide) (by decide) ready81 (by decide +kernel) (by decide +kernel)
theorem value165 : Target.{u} 7 10141282176029783111554771976322 10141436918534693784157862232262 :=
  C28LongNumeric.leaf r81 (by decide) (by decide) ready81 (by decide +kernel) (by decide +kernel)
theorem value200 : Target.{u} 7 10141282176029783111554771976354 10141436918534693784157862232294 :=
  C28LongNumeric.leaf r81 (by decide) (by decide) ready81 (by decide +kernel) (by decide +kernel)
theorem value274 : Target.{u} 7 10141282176029783111554771976362 10141282176029783111554771976426 :=
  C28LongNumeric.leaf r81 (by decide) (by decide) ready81 (by decide +kernel) (by decide +kernel)
private def r82 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,4),31761582096⟩,⟨(1,6),31810794576⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(4,6),1985229328,4,6⟩],[⟨(0,3),(4,6),1,31830909824⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready82 : r82.valid (C28ChordBounds.chord 10141282173668590862370938814498)=true :=
  C28LongCover.complete r82 (C28ChordBounds.chord 10141282173668590862370938814498) (by decide +kernel) (C28LongCover.check_sound r82 (by decide +kernel))
theorem value82 : Target.{u} 7 10141282173668590862370938814498 10141436916173510542173283811426 :=
  C28LongNumeric.leaf r82 (by decide) (by decide) ready82 (by decide +kernel) (by decide +kernel)
theorem value98 : Target.{u} 7 10141282173668590862370938814626 10141282173668599869638921421026 :=
  C28LongNumeric.leaf r82 (by decide) (by decide) ready82 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC28Long7
