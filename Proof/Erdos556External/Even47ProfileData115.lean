module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 115. -/
namespace Erdos556External.Even47ProfileData115

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<459 then
    if s<229 then
      if s<114 then
        if s<57 then
          if s<28 then
            if s<14 then
              if s<7 then
                if s<3 then
                  if s<1 then
                    0
                  else
                    0+1*(s-1)
                else
                  if s<5 then
                    3+3*(s-3)
                  else
                    10+5*(s-5)
              else
                if s<10 then
                  if s<8 then
                    21
                  else
                    28+8*(s-8)
                else
                  if s<12 then
                    45+10*(s-10)
                  else
                    66+12*(s-12)
            else
              if s<21 then
                if s<17 then
                  if s<15 then
                    91
                  else
                    105+15*(s-15)
                else
                  if s<19 then
                    136+17*(s-17)
                  else
                    171+19*(s-19)
              else
                if s<24 then
                  if s<22 then
                    210
                  else
                    231+22*(s-22)
                else
                  if s<26 then
                    276+24*(s-24)
                  else
                    325+26*(s-26)
          else
            if s<42 then
              if s<35 then
                if s<31 then
                  if s<29 then
                    378
                  else
                    406+29*(s-29)
                else
                  if s<33 then
                    465+31*(s-31)
                  else
                    528+33*(s-33)
              else
                if s<38 then
                  if s<36 then
                    595
                  else
                    630+36*(s-36)
                else
                  if s<40 then
                    703+38*(s-38)
                  else
                    780+40*(s-40)
            else
              if s<49 then
                if s<45 then
                  if s<43 then
                    861
                  else
                    903+43*(s-43)
                else
                  if s<47 then
                    990+45*(s-45)
                  else
                    1081+47*(s-47)
              else
                if s<53 then
                  if s<51 then
                    1176+49*(s-49)
                  else
                    1275+51*(s-51)
                else
                  if s<55 then
                    1378+53*(s-53)
                  else
                    1485+55*(s-55)
        else
          if s<85 then
            if s<71 then
              if s<64 then
                if s<60 then
                  if s<58 then
                    1596
                  else
                    1653+58*(s-58)
                else
                  if s<62 then
                    1770+60*(s-60)
                  else
                    1891+62*(s-62)
              else
                if s<67 then
                  if s<65 then
                    2016
                  else
                    2080+65*(s-65)
                else
                  if s<69 then
                    2211+67*(s-67)
                  else
                    2346+69*(s-69)
            else
              if s<78 then
                if s<74 then
                  if s<72 then
                    2485
                  else
                    2556+72*(s-72)
                else
                  if s<76 then
                    2701+74*(s-74)
                  else
                    2850+76*(s-76)
              else
                if s<81 then
                  if s<79 then
                    3003
                  else
                    3081+79*(s-79)
                else
                  if s<83 then
                    3240+81*(s-81)
                  else
                    3403+83*(s-83)
          else
            if s<99 then
              if s<92 then
                if s<88 then
                  if s<86 then
                    3570
                  else
                    3655+86*(s-86)
                else
                  if s<90 then
                    3828+88*(s-88)
                  else
                    4005+90*(s-90)
              else
                if s<95 then
                  if s<93 then
                    4186
                  else
                    4278+93*(s-93)
                else
                  if s<97 then
                    4465+95*(s-95)
                  else
                    4656+97*(s-97)
            else
              if s<106 then
                if s<102 then
                  if s<100 then
                    4851
                  else
                    4950+100*(s-100)
                else
                  if s<104 then
                    5151+102*(s-102)
                  else
                    5356+104*(s-104)
              else
                if s<110 then
                  if s<108 then
                    5565+106*(s-106)
                  else
                    5778+108*(s-108)
                else
                  if s<112 then
                    5995+110*(s-110)
                  else
                    6216+112*(s-112)
      else
        if s<171 then
          if s<142 then
            if s<128 then
              if s<121 then
                if s<117 then
                  if s<115 then
                    6441
                  else
                    6555+115*(s-115)
                else
                  if s<119 then
                    6786+117*(s-117)
                  else
                    7021+119*(s-119)
              else
                if s<124 then
                  if s<122 then
                    7260
                  else
                    7381+122*(s-122)
                else
                  if s<126 then
                    7626+124*(s-124)
                  else
                    7875+126*(s-126)
            else
              if s<135 then
                if s<131 then
                  if s<129 then
                    8128
                  else
                    8256+129*(s-129)
                else
                  if s<133 then
                    8515+131*(s-131)
                  else
                    8778+133*(s-133)
              else
                if s<138 then
                  if s<136 then
                    9045
                  else
                    9180+136*(s-136)
                else
                  if s<140 then
                    9453+138*(s-138)
                  else
                    9730+140*(s-140)
          else
            if s<156 then
              if s<149 then
                if s<145 then
                  if s<143 then
                    10011
                  else
                    10153+143*(s-143)
                else
                  if s<147 then
                    10440+145*(s-145)
                  else
                    10731+147*(s-147)
              else
                if s<152 then
                  if s<150 then
                    11026
                  else
                    11175+150*(s-150)
                else
                  if s<154 then
                    11476+152*(s-152)
                  else
                    11781+154*(s-154)
            else
              if s<163 then
                if s<159 then
                  if s<157 then
                    12090
                  else
                    12246+157*(s-157)
                else
                  if s<161 then
                    12561+159*(s-159)
                  else
                    12880+161*(s-161)
              else
                if s<167 then
                  if s<165 then
                    13203+163*(s-163)
                  else
                    13530+165*(s-165)
                else
                  if s<169 then
                    13861+167*(s-167)
                  else
                    14196+169*(s-169)
        else
          if s<200 then
            if s<185 then
              if s<178 then
                if s<174 then
                  if s<172 then
                    14535
                  else
                    14706+172*(s-172)
                else
                  if s<176 then
                    15051+174*(s-174)
                  else
                    15400+176*(s-176)
              else
                if s<181 then
                  if s<179 then
                    15753
                  else
                    15931+179*(s-179)
                else
                  if s<183 then
                    16290+181*(s-181)
                  else
                    16653+183*(s-183)
            else
              if s<192 then
                if s<188 then
                  if s<186 then
                    17020
                  else
                    17205+186*(s-186)
                else
                  if s<190 then
                    17578+188*(s-188)
                  else
                    17955+190*(s-190)
              else
                if s<196 then
                  if s<194 then
                    18336+192*(s-192)
                  else
                    18721+194*(s-194)
                else
                  if s<198 then
                    19110+196*(s-196)
                  else
                    19503+198*(s-198)
          else
            if s<214 then
              if s<207 then
                if s<203 then
                  if s<201 then
                    19900
                  else
                    20100+201*(s-201)
                else
                  if s<205 then
                    20503+203*(s-203)
                  else
                    20910+205*(s-205)
              else
                if s<210 then
                  if s<208 then
                    21321
                  else
                    21528+208*(s-208)
                else
                  if s<212 then
                    21945+210*(s-210)
                  else
                    22366+212*(s-212)
            else
              if s<221 then
                if s<217 then
                  if s<215 then
                    22791
                  else
                    23005+215*(s-215)
                else
                  if s<219 then
                    23436+217*(s-217)
                  else
                    23871+219*(s-219)
              else
                if s<225 then
                  if s<223 then
                    24310+221*(s-221)
                  else
                    24753+223*(s-223)
                else
                  if s<227 then
                    25200+225*(s-225)
                  else
                    25651+227*(s-227)
    else
      if s<344 then
        if s<286 then
          if s<257 then
            if s<243 then
              if s<236 then
                if s<232 then
                  if s<230 then
                    26106
                  else
                    26107+2*(s-230)
                else
                  if s<234 then
                    26112+4*(s-232)
                  else
                    26121+6*(s-234)
              else
                if s<239 then
                  if s<237 then
                    26134
                  else
                    26142+9*(s-237)
                else
                  if s<241 then
                    26161+11*(s-239)
                  else
                    26184+13*(s-241)
            else
              if s<250 then
                if s<246 then
                  if s<244 then
                    26211
                  else
                    26226+16*(s-244)
                else
                  if s<248 then
                    26259+18*(s-246)
                  else
                    26296+20*(s-248)
              else
                if s<253 then
                  if s<251 then
                    26337
                  else
                    26359+23*(s-251)
                else
                  if s<255 then
                    26406+25*(s-253)
                  else
                    26457+27*(s-255)
          else
            if s<271 then
              if s<264 then
                if s<260 then
                  if s<258 then
                    26512
                  else
                    26541+30*(s-258)
                else
                  if s<262 then
                    26602+32*(s-260)
                  else
                    26667+34*(s-262)
              else
                if s<267 then
                  if s<265 then
                    26736
                  else
                    26772+37*(s-265)
                else
                  if s<269 then
                    26847+39*(s-267)
                  else
                    26926+41*(s-269)
            else
              if s<278 then
                if s<274 then
                  if s<272 then
                    27009
                  else
                    27052+44*(s-272)
                else
                  if s<276 then
                    27141+46*(s-274)
                  else
                    27234+48*(s-276)
              else
                if s<282 then
                  if s<280 then
                    27331+50*(s-278)
                  else
                    27432+52*(s-280)
                else
                  if s<284 then
                    27537+54*(s-282)
                  else
                    27646+56*(s-284)
        else
          if s<315 then
            if s<300 then
              if s<293 then
                if s<289 then
                  if s<287 then
                    27759
                  else
                    27817+59*(s-287)
                else
                  if s<291 then
                    27936+61*(s-289)
                  else
                    28059+63*(s-291)
              else
                if s<296 then
                  if s<294 then
                    28186
                  else
                    28251+66*(s-294)
                else
                  if s<298 then
                    28384+68*(s-296)
                  else
                    28521+70*(s-298)
            else
              if s<307 then
                if s<303 then
                  if s<301 then
                    28662
                  else
                    28734+73*(s-301)
                else
                  if s<305 then
                    28881+75*(s-303)
                  else
                    29032+77*(s-305)
              else
                if s<311 then
                  if s<309 then
                    29187+79*(s-307)
                  else
                    29346+81*(s-309)
                else
                  if s<313 then
                    29509+83*(s-311)
                  else
                    29676+85*(s-313)
          else
            if s<329 then
              if s<322 then
                if s<318 then
                  if s<316 then
                    29847
                  else
                    29934+88*(s-316)
                else
                  if s<320 then
                    30111+90*(s-318)
                  else
                    30292+92*(s-320)
              else
                if s<325 then
                  if s<323 then
                    30477
                  else
                    30571+95*(s-323)
                else
                  if s<327 then
                    30762+97*(s-325)
                  else
                    30957+99*(s-327)
            else
              if s<336 then
                if s<332 then
                  if s<330 then
                    31156
                  else
                    31257+102*(s-330)
                else
                  if s<334 then
                    31462+104*(s-332)
                  else
                    31671+106*(s-334)
              else
                if s<340 then
                  if s<338 then
                    31884+108*(s-336)
                  else
                    32101+110*(s-338)
                else
                  if s<342 then
                    32322+112*(s-340)
                  else
                    32547+114*(s-342)
      else
        if s<401 then
          if s<372 then
            if s<358 then
              if s<351 then
                if s<347 then
                  if s<345 then
                    32776
                  else
                    32892+117*(s-345)
                else
                  if s<349 then
                    33127+119*(s-347)
                  else
                    33366+121*(s-349)
              else
                if s<354 then
                  if s<352 then
                    33609
                  else
                    33732+124*(s-352)
                else
                  if s<356 then
                    33981+126*(s-354)
                  else
                    34234+128*(s-356)
            else
              if s<365 then
                if s<361 then
                  if s<359 then
                    34491
                  else
                    34621+131*(s-359)
                else
                  if s<363 then
                    34884+133*(s-361)
                  else
                    35151+135*(s-363)
              else
                if s<368 then
                  if s<366 then
                    35422
                  else
                    35559+138*(s-366)
                else
                  if s<370 then
                    35836+140*(s-368)
                  else
                    36117+142*(s-370)
          else
            if s<386 then
              if s<379 then
                if s<375 then
                  if s<373 then
                    36402
                  else
                    36546+145*(s-373)
                else
                  if s<377 then
                    36837+147*(s-375)
                  else
                    37132+149*(s-377)
              else
                if s<382 then
                  if s<380 then
                    37431
                  else
                    37582+152*(s-380)
                else
                  if s<384 then
                    37887+154*(s-382)
                  else
                    38196+156*(s-384)
            else
              if s<393 then
                if s<389 then
                  if s<387 then
                    38509
                  else
                    38667+159*(s-387)
                else
                  if s<391 then
                    38986+161*(s-389)
                  else
                    39309+163*(s-391)
              else
                if s<397 then
                  if s<395 then
                    39636+165*(s-393)
                  else
                    39967+167*(s-395)
                else
                  if s<399 then
                    40302+169*(s-397)
                  else
                    40641+171*(s-399)
        else
          if s<430 then
            if s<415 then
              if s<408 then
                if s<404 then
                  if s<402 then
                    40984
                  else
                    41157+174*(s-402)
                else
                  if s<406 then
                    41506+176*(s-404)
                  else
                    41859+178*(s-406)
              else
                if s<411 then
                  if s<409 then
                    42216
                  else
                    42396+181*(s-409)
                else
                  if s<413 then
                    42759+183*(s-411)
                  else
                    43126+185*(s-413)
            else
              if s<422 then
                if s<418 then
                  if s<416 then
                    43497
                  else
                    43684+188*(s-416)
                else
                  if s<420 then
                    44061+190*(s-418)
                  else
                    44442+192*(s-420)
              else
                if s<426 then
                  if s<424 then
                    44827+194*(s-422)
                  else
                    45216+196*(s-424)
                else
                  if s<428 then
                    45609+198*(s-426)
                  else
                    46006+200*(s-428)
          else
            if s<444 then
              if s<437 then
                if s<433 then
                  if s<431 then
                    46407
                  else
                    46609+203*(s-431)
                else
                  if s<435 then
                    47016+205*(s-433)
                  else
                    47427+207*(s-435)
              else
                if s<440 then
                  if s<438 then
                    47842
                  else
                    48051+210*(s-438)
                else
                  if s<442 then
                    48472+212*(s-440)
                  else
                    48897+214*(s-442)
            else
              if s<451 then
                if s<447 then
                  if s<445 then
                    49326
                  else
                    49542+217*(s-445)
                else
                  if s<449 then
                    49977+219*(s-447)
                  else
                    50416+221*(s-449)
              else
                if s<455 then
                  if s<453 then
                    50859+223*(s-451)
                  else
                    51306+225*(s-453)
                else
                  if s<457 then
                    51757+227*(s-455)
                  else
                    52212+229*(s-457)
  else
    if s<688 then
      if s<573 then
        if s<516 then
          if s<487 then
            if s<473 then
              if s<466 then
                if s<462 then
                  if s<460 then
                    52563
                  else
                    52683+121*(s-460)
                else
                  if s<464 then
                    52925+121*(s-462)
                  else
                    53167+122*(s-464)
              else
                if s<469 then
                  53411+122*(s-466)
                else
                  53778+123*(s-469)
            else
              if s<480 then
                if s<476 then
                  54271+124*(s-473)
                else
                  54643+125*(s-476)
              else
                if s<483 then
                  55143+126*(s-480)
                else
                  if s<485 then
                    55521+126*(s-483)
                  else
                    55774+127*(s-485)
          else
            if s<501 then
              if s<494 then
                if s<490 then
                  if s<488 then
                    56028
                  else
                    56155+128*(s-488)
                else
                  if s<492 then
                    56411+128*(s-490)
                  else
                    56667+129*(s-492)
              else
                if s<497 then
                  56925+129*(s-494)
                else
                  57313+130*(s-497)
            else
              if s<508 then
                if s<504 then
                  57834+131*(s-501)
                else
                  58227+132*(s-504)
              else
                if s<512 then
                  58755+133*(s-508)
                else
                  59287+134*(s-512)
        else
          if s<544 then
            if s<530 then
              if s<523 then
                if s<519 then
                  59823+135*(s-516)
                else
                  if s<521 then
                    60228+135*(s-519)
                  else
                    60499+136*(s-521)
              else
                if s<526 then
                  if s<524 then
                    60771
                  else
                    60907+137*(s-524)
                else
                  if s<528 then
                    61181+137*(s-526)
                  else
                    61455+138*(s-528)
            else
              if s<537 then
                if s<533 then
                  61731+138*(s-530)
                else
                  62146+139*(s-533)
              else
                if s<540 then
                  62703+140*(s-537)
                else
                  63123+141*(s-540)
          else
            if s<558 then
              if s<551 then
                if s<547 then
                  63687+142*(s-544)
                else
                  if s<549 then
                    64113+142*(s-547)
                  else
                    64398+143*(s-549)
              else
                if s<554 then
                  if s<552 then
                    64684
                  else
                    64827+144*(s-552)
                else
                  if s<556 then
                    65115+144*(s-554)
                  else
                    65403+145*(s-556)
            else
              if s<565 then
                if s<561 then
                  65693+145*(s-558)
                else
                  66129+146*(s-561)
              else
                if s<569 then
                  66714+147*(s-565)
                else
                  67303+148*(s-569)
      else
        if s<630 then
          if s<601 then
            if s<587 then
              if s<580 then
                if s<576 then
                  67896+149*(s-573)
                else
                  68343+150*(s-576)
              else
                if s<583 then
                  68943+151*(s-580)
                else
                  if s<585 then
                    69396+151*(s-583)
                  else
                    69699+152*(s-585)
            else
              if s<594 then
                if s<590 then
                  if s<588 then
                    70003
                  else
                    70155+153*(s-588)
                else
                  if s<592 then
                    70461+153*(s-590)
                  else
                    70767+154*(s-592)
              else
                if s<597 then
                  71075+154*(s-594)
                else
                  71538+155*(s-597)
          else
            if s<615 then
              if s<608 then
                if s<604 then
                  72159+156*(s-601)
                else
                  72627+157*(s-604)
              else
                if s<611 then
                  73255+158*(s-608)
                else
                  if s<613 then
                    73729+158*(s-611)
                  else
                    74046+159*(s-613)
            else
              if s<622 then
                if s<618 then
                  if s<616 then
                    74364
                  else
                    74523+160*(s-616)
                else
                  if s<620 then
                    74843+160*(s-618)
                  else
                    75163+161*(s-620)
              else
                if s<626 then
                  if s<624 then
                    75485+161*(s-622)
                  else
                    75807+162*(s-624)
                else
                  if s<628 then
                    76131+162*(s-626)
                  else
                    76455+163*(s-628)
        else
          if s<659 then
            if s<644 then
              if s<637 then
                if s<633 then
                  76781+163*(s-630)
                else
                  77271+164*(s-633)
              else
                if s<640 then
                  77928+165*(s-637)
                else
                  78423+166*(s-640)
            else
              if s<651 then
                if s<647 then
                  79087+167*(s-644)
                else
                  if s<649 then
                    79588+167*(s-647)
                  else
                    79923+168*(s-649)
              else
                if s<655 then
                  if s<653 then
                    80259+168*(s-651)
                  else
                    80596+169*(s-653)
                else
                  if s<657 then
                    80934+169*(s-655)
                  else
                    81273+170*(s-657)
          else
            if s<673 then
              if s<666 then
                if s<662 then
                  if s<660 then
                    81613
                  else
                    81783+171*(s-660)
                else
                  if s<664 then
                    82125+171*(s-662)
                  else
                    82467+172*(s-664)
              else
                if s<669 then
                  82811+172*(s-666)
                else
                  83328+173*(s-669)
            else
              if s<680 then
                if s<676 then
                  84021+174*(s-673)
                else
                  84543+175*(s-676)
              else
                if s<684 then
                  85243+176*(s-680)
                else
                  85947+177*(s-684)
    else
      if s<803 then
        if s<745 then
          if s<716 then
            if s<702 then
              if s<695 then
                if s<691 then
                  86655+178*(s-688)
                else
                  if s<693 then
                    87189+178*(s-691)
                  else
                    87546+179*(s-693)
              else
                if s<698 then
                  if s<696 then
                    87904
                  else
                    88083+180*(s-696)
                else
                  if s<700 then
                    88443+180*(s-698)
                  else
                    88803+181*(s-700)
            else
              if s<709 then
                if s<705 then
                  89165+181*(s-702)
                else
                  89709+182*(s-705)
              else
                if s<712 then
                  90438+183*(s-709)
                else
                  90987+184*(s-712)
          else
            if s<730 then
              if s<723 then
                if s<719 then
                  91723+185*(s-716)
                else
                  if s<721 then
                    92278+185*(s-719)
                  else
                    92649+186*(s-721)
              else
                if s<726 then
                  if s<724 then
                    93021
                  else
                    93207+187*(s-724)
                else
                  if s<728 then
                    93581+187*(s-726)
                  else
                    93955+188*(s-728)
            else
              if s<737 then
                if s<733 then
                  94331+188*(s-730)
                else
                  94896+189*(s-733)
              else
                if s<741 then
                  95653+190*(s-737)
                else
                  96414+191*(s-741)
        else
          if s<774 then
            if s<759 then
              if s<752 then
                if s<748 then
                  97179+192*(s-745)
                else
                  97755+193*(s-748)
              else
                if s<755 then
                  98527+194*(s-752)
                else
                  if s<757 then
                    99109+194*(s-755)
                  else
                    99498+195*(s-757)
            else
              if s<766 then
                if s<762 then
                  if s<760 then
                    99888
                  else
                    100083+196*(s-760)
                else
                  if s<764 then
                    100475+196*(s-762)
                  else
                    100867+197*(s-764)
              else
                if s<770 then
                  if s<768 then
                    101261+197*(s-766)
                  else
                    101655+198*(s-768)
                else
                  if s<772 then
                    102051+198*(s-770)
                  else
                    102447+199*(s-772)
          else
            if s<788 then
              if s<781 then
                if s<777 then
                  102845+199*(s-774)
                else
                  103443+200*(s-777)
              else
                if s<784 then
                  104244+201*(s-781)
                else
                  104847+202*(s-784)
            else
              if s<795 then
                if s<791 then
                  if s<789 then
                    105675
                  else
                    105900+224*(s-789)
                else
                  if s<793 then
                    106349+226*(s-791)
                  else
                    106800+226*(s-793)
              else
                if s<799 then
                  if s<797 then
                    107252+226*(s-795)
                  else
                    107705+226*(s-797)
                else
                  if s<801 then
                    108158+227*(s-799)
                  else
                    108613+227*(s-801)
      else
        if s<860 then
          if s<831 then
            if s<817 then
              if s<810 then
                if s<806 then
                  109068+228*(s-803)
                else
                  109753+229*(s-806)
              else
                if s<813 then
                  110669+230*(s-810)
                else
                  if s<815 then
                    111359+230*(s-813)
                  else
                    111820+230*(s-815)
            else
              if s<824 then
                if s<820 then
                  112282+231*(s-817)
                else
                  112976+232*(s-820)
              else
                if s<827 then
                  113905+233*(s-824)
                else
                  114604+234*(s-827)
          else
            if s<845 then
              if s<838 then
                if s<834 then
                  if s<832 then
                    115540
                  else
                    115774+235*(s-832)
                else
                  if s<836 then
                    116244+235*(s-834)
                  else
                    116715+235*(s-836)
              else
                if s<841 then
                  117186+236*(s-838)
                else
                  117895+237*(s-841)
            else
              if s<852 then
                if s<848 then
                  118843+238*(s-845)
                else
                  if s<850 then
                    119557+238*(s-848)
                  else
                    120034+239*(s-850)
              else
                if s<856 then
                  if s<854 then
                    120512+239*(s-852)
                  else
                    120991+239*(s-854)
                else
                  if s<858 then
                    121470+241*(s-856)
                  else
                    121951+241*(s-858)
        else
          if s<889 then
            if s<874 then
              if s<867 then
                if s<863 then
                  122433+241*(s-860)
                else
                  if s<865 then
                    123157+241*(s-863)
                  else
                    123640+243*(s-865)
              else
                if s<870 then
                  124125+243*(s-867)
                else
                  if s<872 then
                    124854+244*(s-870)
                  else
                    125341+244*(s-872)
            else
              if s<881 then
                if s<877 then
                  if s<875 then
                    125829
                  else
                    126073+245*(s-875)
                else
                  if s<879 then
                    126563+245*(s-877)
                  else
                    127053+246*(s-879)
              else
                if s<885 then
                  if s<883 then
                    127544+246*(s-881)
                  else
                    128036+247*(s-883)
                else
                  if s<887 then
                    128529+247*(s-885)
                  else
                    129023+248*(s-887)
          else
            if s<903 then
              if s<896 then
                if s<892 then
                  129518+248*(s-889)
                else
                  if s<894 then
                    130262+249*(s-892)
                  else
                    130759+249*(s-894)
              else
                if s<899 then
                  if s<897 then
                    131257
                  else
                    131507+249*(s-897)
                else
                  if s<901 then
                    132006+250*(s-899)
                  else
                    132507+250*(s-901)
            else
              if s<910 then
                if s<906 then
                  133008+251*(s-903)
                else
                  133761+252*(s-906)
              else
                if s<914 then
                  if s<912 then
                    134770+252*(s-910)
                  else
                    135275+253*(s-912)
                else
                  if s<916 then
                    135781+254*(s-914)
                  else
                    136288+254*(s-916)

private theorem slice_0 :
    FiniteBooleanRows.slice 918 32 (row 115 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 918 32 (row 115 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 918 32 (row 115 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 918 32 (row 115 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 918 32 (row 115 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 918 32 (row 115 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 918 32 (row 115 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 918 32 (row 115 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 918 32 (row 115 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 918 32 (row 115 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 918 32 (row 115 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 918 32 (row 115 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 918 32 (row 115 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 918 32 (row 115 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 918 32 (row 115 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 918 32 (row 115 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 918 32 (row 115 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 918 32 (row 115 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 918 32 (row 115 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 918 32 (row 115 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 918 32 (row 115 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 918 32 (row 115 values) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 918 32 (row 115 values) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 918 32 (row 115 values) 23=true := by decide +kernel

private theorem slice_24 :
    FiniteBooleanRows.slice 918 32 (row 115 values) 24=true := by decide +kernel

private theorem slice_25 :
    FiniteBooleanRows.slice 918 32 (row 115 values) 25=true := by decide +kernel

private theorem slice_26 :
    FiniteBooleanRows.slice 918 32 (row 115 values) 26=true := by decide +kernel

private theorem slice_27 :
    FiniteBooleanRows.slice 918 32 (row 115 values) 27=true := by decide +kernel

private theorem slice_28 :
    FiniteBooleanRows.slice 918 32 (row 115 values) 28=true := by decide +kernel

private theorem rows : (List.range (order 115+1)).all (row 115 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<29 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨
    i=28 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact slice_0
  · exact slice_1
  · exact slice_2
  · exact slice_3
  · exact slice_4
  · exact slice_5
  · exact slice_6
  · exact slice_7
  · exact slice_8
  · exact slice_9
  · exact slice_10
  · exact slice_11
  · exact slice_12
  · exact slice_13
  · exact slice_14
  · exact slice_15
  · exact slice_16
  · exact slice_17
  · exact slice_18
  · exact slice_19
  · exact slice_20
  · exact slice_21
  · exact slice_22
  · exact slice_23
  · exact slice_24
  · exact slice_25
  · exact slice_26
  · exact slice_27
  · exact slice_28

theorem profile : Nonempty (Profile 115) :=
  profile_from_rows 115 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData115
