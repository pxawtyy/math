#!/usr/bin/env python3
"""
Zero-float64 pure-integer verifier extending Corollary cor:binary_orbit_graph_28
in Erdos28/papers/paper5/paper5.tex to the 40th small-order prime pair:

  (1783, 193): d = 3, |V| = 590, alpha <= floor(12379 / 50) = 247 < k = 250

using a weighted dual cover by cliques (K_1, K_2, K_3; capacity 1) and odd cycles
(C_5; capacity 2, and C_7; capacity 3, not necessarily induced).
Pure integer arithmetic (ZERO float64).
"""
import base64
import json
import sys
import time
import zlib

PAYLOAD = (
    "c-nPaS+=Y?uAC4bxWi^Fch&r-@f3{=<UX&~J+(6t*v3{93Mv2luguksa<`)$b(}~1S8AL0@!x;#h_9pk@A&UN%2BR6KJ}xFxM9V|7I)60xA<7v(XV5a!F%r#--<4mxJ%d9QPvfLD?X2-)^W5tIAZPR(QZBvU+xeL+*IykT<sVOceQfVxNFY16YId2n7>>{y-wVG9jzU+9(`azv6>k4UNIC`UE@WLYlW06kFV>fvHH<F#IeTvxMJCw_&Tl_yZ0Cp;<E6ax1U&Li%mFVw_*+T=Idi6u`PG^YU;(MwW}YU%a8Sxn6+c3UNJ^&>565P5*ILOjSI2f5i^ZB@kp$&V%@O~6L<93f>>j_;$p)X6&FT)8Ga;opw3uz$BP#3ZEVwuk!KuG+%=|F8(VYY0<MSLD~=<M?T$;M#Q^ivfs|umxRa8&L+3i;BxAKbW;|noXX6RS)gCH=8{=K#4vbun7(2GV#^^0hsCB;HF^`FtuiP2#Qk?jVTVu{R=K<y7bllB&d~&Wh;1~jn<7FssJXaTPz!))JkB4!@aV_T68P|^M9qWjXki|W59TUd5G0GW=*W%C?ZjbNr0<n=LHnrDy;bB$4B4fS*aqO%#WcYHwV^L5(o=4u?Fh!iUu1;$59b<%2k24lRmBlJT$>R7%ywzzv$8u#vD{hXX90RM4?TCek0>oy<N1QJ8&ig=nE_`1qEG~1GLVqCgRzZJ{2^|eH8ev*G-TAsauy19`D&lg(AzrZEc>i+i&|-NN7J@xF<C*j3q&CnFd%3GGV>e=;*k|k|c7p0(a2ZB4@V+<Zx^#DZEiJVk`-S&xu=d)p(NHX|6W7DwVVv<;Oc?+5byC;z>WPoHFBce7T!+(%f3cf`?xEsxj|mGlfp+7|v9T-uO&DCf!98WTFy=FksNxJ`2EBh+SUK>bU5Zt8L~&O0fG3P6YP?a?fyUjjt{9=iYn?DTzEO-C%Yn{JIJ3~^Dbo)#h$Z$gjtfR{OAQD7U}$R$Ue0*9(|LxDg)zlZwoscIuh8iUZuqqx?t0*ju*39ku@?ElSZS!!!aY^{bz!~Okjh!>MSaFq>@d7R!TFyarAqDZ^L0HoF?6WHy}=<v;c1{T0NiCv(xDk={Ivyyx>X!^IOL8OPZt}<-f_&ap4j!#ntk<^hsHCF{glg^Fq(LmwDnVV4i`9~2`4pmv?8bF>m@u%!{WPLe>j{T>M|gMrQeQK3%YyK7-5uJPAFvT_C2}F6%Il>96_@0mm08{Hnhrko7Bd3<GQSadbH@?E4Hahuc0fUWjz*E;c?sPQDP=|ml&mtYW0YnkLv}ha6+L9?xBuRRZgE0z4Fj`BhIyjhzxXqC28J_e;rY7@E*B{ZB20k6*G6g7rYT%PmgF-;MxfsE_o^VA1nb5r^$KndT+cJPAKld^=n7kR-ucCL8sg}!3bnSo`Dm<d#&gGeUP{q{~DAVCJkjjrOk9o@cvaRmV<iSEn*mB+0`8(V`Ll*!bF`2oz*iy0B{hdJ)m3XFj{~YfJ<=rj)*B3QbMhJXk0~1zhI|TyWuE=;mbmpUHke7n;xqx5c8$$zFud^K&{>GmHwf@+hUw~``j$3vAeLputVw{uG?WyJ31Aho-}qCeS-^wGZYLP+Y8X@SG9odA=U{0#2ey$(oL3*fORS!F8I+~rc(f90DEGk1;J%zBnL_bQaUGtMFb76YG7|LX*?BkcH%QAeR%26|BeM>ij4hmbigDE{IO3<uZ`#9^x%#f!%VgI!RKP;flZHpGiQbZAZFZ(_cq*%(W1gc&h}P<!gVzG<c6?%8`MCb5bC!z0{(R!o&h8Mh`hG9V`1*euu<WcS5+M65j)QGd#erR20Vk43}LT^<<sCGrWhDyWN-%fMj)?r2DKBNSx_2B090=)PZcUm^J?^BSn*KI^|lTk$2bXajYUHD+X?+RxgY)XY1dGN(SZJMTFu~MW7LjAg}#Oi;dbcoa`D`|YbN3z6tviuhVV;F)ue$H5iHhATmt8wSq%)d#sNC+80Zp>0!>UE91d{FlX4veD8F+{yr%lL6ULQLU8gNd60}<S?2{@B4IeW6zS3BY*4rD`$4pSf*tJf>iTC(QE7o@o=W_L5Qovy)2M34Y8RM)O0Pf5K!v_%IAdFsklsK!>qh1F;(X}+ZaJZ@ga8#QW;t|J7!Li_lhElGcVusKA=jm7vK4l1sza1#5amg6D!98_3o$tt@Xa~XwaM^{0<I&4H+OTsGl4GlZIGMWEsX-}Y0*a$t#Ac=IY~Y9|Z$>}`{KP??3PfKawhHj#%q*4C2EP)wyw?+}r=O||?ifKmJ|jOIgX2EZ4ByDtJ1w+XN~2N$XHb{4TH28v0I$o_VHE-+ogS)8#P2{X2QtgK{A8|`$!L}9kXwk^@sTq%WabD+%L|T00OrobU5&1pX{sdUMo2ku(8Y#TCFumyuc&rP2_zf{2=UDMJa_#OG3*W{nuC}JSxZGq@X1cQGuejIRmS&PjrIfUY{msU?P<<x5p4?hw9tDEawFm2F7h1>`8baW`F+Wp$<hwBgSvjCfo$=KR}f=DJ)k8TdBu*x2S?B<@Eo4LC_O!tT1;99(Vx%|N1eIrZB@EF;42Bk7L<9zPk@^#OlyWSaKKxf6+#AW8=nEvg+i8zmoOLP3&5eV$3vU|Z=-H8=EMxdZCp_d3+ESS!(6^29F(PiN*PvLIO+M4uCLIp+`@uk%P5KFiSr_vLVOVx5Fn$5AQo{aW2b#G7AKT!7Zwk@GwsAkHRb$QWv~W)Ffti_$&qRd1Z})!TRD6Tg@iPcP^PHe&vFZZ3>ydxnD+wM<ck~0Zs0iRulBwO^O+-AsSu=5B;~sv6N*gF9fuPVBuIYgcpQ;7l;mQ{Q^@BTJZ&MTCk=F3x>5?v1E&i_wx!S`%)#`yBhVnoBG?k4Y%!KHE-@m=2<x?SSrm`TKwgkwD{(X;XATJvU*fedvLl|lL7E2?2#WFbSy}xfUhk*D`y5PNd0GJ@<0dG^(6TAqgcjTm(v>2A^GLyl5dOuRIZL6ef!hRG0l2e>Ci2Ocf&gMCP#ntf%5p3POR5axPmp|x2a=S!USjfM1)2#e^vU-MvCd3s2iXFg(soj>R~C7esV@QzLW+Pivdkmi0~mC+C(bVeR|@e+MI0%LZKapw-z+5@tS{lP5ZD!|5wuY8%cwquNE^2DI3y&mhg-_evm>Pgrt(b!G<0~;iX<I`W<ex=*xqSrYw&i3!y-eyef$(=7S|%wF!J~eKm^0JgA62epf0rOELmbO0;D^%ZjF3#WcWO&2hP{Y)KC~lszKt=xlgNrZBSMPIso5HH&!B8xa669=eQUl@m}klFkp{h5tpd8^Py1{bznt|pxne*UrAO%6HCZ23s?g8HT<liE=XKtt8jj>mrb`~qp%?$4v64xMyDrTN$CLoC<0?izM4<%I56m(g3?2`mY?NhhAqZa$Yd(@K<rn<F%$YCWsON2(gh_H6lcIIztruS;(`!?gdRD{mLpKn`T!7;fowSHyKM1Y2+IH^k^DVRUvDum-godq&<<xwH2_EeSU|kHM2DpqKGlI!XkS~Z0|K{ZjuiTGd)+%7ko5zafMm*%yXcKjtMxISlv3LfVc~IOS$ArF-BMG4mG;pr#>U4MEu{r(F;4W@mg!m(g*XXUGD6knND=f6aQY;E9gnMqOu?`-(U;F{-Nq)T&OQ8taG5zCEM76LfnTK)S(yv%K-=gp2EksbQhG`82GGt-drP%)T^k1c<Ka{CE<9;I`I)=w<rC5%z=1q1)hXN-c6<~sGtT-FHUwmN|JYOPSUpW!e8m-S07b7Qrv-tAOFb|qB5r+;j00em01C*u3u-1kpXK?$2tXB@1RVxGh+5<^L<1nkIGSkiwE=ns5=G*G>B}h<_=@4-DsziJVnl0H$5@D)IW~FJx0Ua)OIBlelGMqSz+4)36XzqT7?)5GftjddmR0D3+lSn2L_Z*~2~LNYzNC3nWdXlZNMVDwiSa???+Q-}@g}UbWOnoalw!W(b60Sjrzf>5ISV`uSz*?oKGmg}6&--lE?Xr@Q$Ny*EkpPm;2_Ve`&@@=K)eQ!pXxS@ab9A=GHBrzvknBU2Q4~S-?)=Ul+_|^8ci0ES^X&@l@zjUfr0}Jk7K*Q;AjFF;uRE1^s8%4j~G<fD}Km+pzzInCZcD%lX}vdjqUna8vPERVib6ooux(&8TRHrz@vgswHr4N@?u7qpxJsgGKB~PkF$6SL9LJ$#j%CE077wMnB_Ge<^Y6yMjr2iTCcKyJ7RB{<irGUd62U-I;F)ap099MOxDgHN`iQZzQHl2G1UiOZ(0Q5C~~i_5D1{Mew#w9i_+xfTseC`tK!(hHz=!P2z8tSWB`@&ow&TiSl25FMd%b4lf%pr;O%y^#g%2qR2-1xq#u~kK*1hYlLfzuH|fd&!(^b@ja&V)FVRbHA<tutN4V=#gN4=v-m<yAiK;9~GJ}Xrg5KgS=Br+G(Xj#fG($Q9+X(>aY`u#?5J*p!#ib}P)q3~?;qlU)EKB7{^bK{9t3h?)f%R-n3=dBR<~MC`58bdK?@}E|?rJY)#_`vSReP!ME6CKTdoJRjoRT{NtPaIF*@@x43-2fDGo8+9T%!3<Ag)&u5NC>=5qEHgcn=PaBo4hF<$~i|ikTvV<q5vxwh*LXMlSC?Vvw5+%qe2MOKpFp;AJ&7Ks!pa>TDqP6-4%;lNdTRA-n>D8(W9ki#K9{g@u-Xi&^ITJiS>bIJaG<*<!r(`~w}mcrARgcmt9gWO?WLG>ehF{8p%;C+#xx`d12+<PwIY$Pvf+R2w8k5rb?RSv9P`)z{F(ZmKph@epjjNmOfH_a+FS_~(^?Ue>N|gT@L3&SEhtS*&h^;Yc;tZb2BQyjYym1&=c6ke{{{YX3_}EJiOinh0eHJNjP$w%yiX6p7A-%wZcFu$22)3@HJcJ;C4#$xKLGHqdb#eCXpspAEbM+~Pcu6-uKulwR2OLJD+}T76*VO6jPa9`WjtUhg&yHXT7(`fk@qG0`o8!sltgP0=18>FL<V@6(;9duK-V5+nI#=8Y8O64?y|>+A<YB@@{}1v)YyqmHVH;Y2ov=z`<k4FjcYIXD*7z)+#zj}Jly^wrQEu~+W}i87mtjlQxyA=z9_e!&fz!pWSF$>eRBUHy~Ab|18v3JgZJOF_Cdx!>3UqPn7R$;1?vrjw$>dUzJV7tkHUo9UJp09zcUW39T#wlO=b?BITjk+hUhh~?*=B#=r5B!UDxU7BTg&@Iz&=L%>)ObZT$#KoN@1#VVj)5l=F3rzA9VR=2(?04UR#O1x2DE}ZqcfCy&ho5j1o3qC*tl<>UYcV}4S|}S27T~(&l@t%Tnff^!RVCV{I@RpQRvEY2q|Ft80+$}m`l{aHL>cA?PY&yb5hyu4nWZ{oKp2KDR<>`*b}UBS_hofRY*iFdj?1Qmq0*XZW*(^B2@n@lDe1mmbz&B014}z^R!+M0pUoiFeJsm`>@khIEl2*gJ3NqhNxmBj4X%@xRkqUTCrv%SHCBy-?Mt$tN9xW#0J$7@PG;2yTaP00F#W-t^;Aj%RqkqfY*S$KB{qZk632?NMwQw2r@B2-yeUjHCZ5?fHQY3{(;@IL1lmTjCf4BKS&kCdY*1LCxzrR8P;Rm)y9V2+*ucrxJHPJkJOa^o8$omyoPRr$USd|?=<QQn{|TQ|0DOzHHp~VL)#qhNw>*<P)KryVGsG3*YE|guiz}&qiN`Nb$|~NOPq!4mGS}b1Y2i30(8*tRnyqQ(m7Pbungd66u4U;hqq`6T+w`)i=~8;;bXuCa_%eQGs8btFJ4i!Zj6?3mC2QLW;cAL;l!yfx3R@QxN-?vdi+mnCzYHJmiybLR1Ggu{D+vA+fRn4KxAf^&tHgkX0I%~*m}<E41~*UN{t$XJDQb**9qHW&MeSj);r_?MtSNh>;JRK#epd~A1ANKO!T{jR=cL@tyke4m<jB9+YyM|~C&M48-qBxOFMf_SPxe!?$CilBh_btIzvZuNy(ng=_VC@61i{#`Er07ZtJH$xIR5dW(%&&;T*cjlP9LG(@ZVkK^E!n#vZR7*U{}5bb5}_NG^AreR_M$IpNi9XusrQpu7vLaBnJ#d<)pp1zEbuL3H^4Jwq>7W+r3N3M7VvVNT#d5UEtQ``CP60CU-w2Jsx_HPBo^;ZM_ITvIgg_e5k#$Y`t;!>E=q+cs)LH$Jf+3KfnGY6i++m*yQlmFZP9if>YJwO&+KIxj)cF>L2;Po(H1>d-;>ll#Q9*>BU1PnNoKu&koSV9zWE*v%dbx9CtgCh>W^xABe$k%rGv~hwlm)RKy?#MLJuVi?^sX?7R>&>{|QWB;4SST?9G$%8IwGN6mE#185Pb%dfbj#iv4Tuv2$a2x6LlbdWV_?P2@r;(HeB^7ctqgLnwI2=^Bfm2OL9<dJm@C=$3C9B5Ix{Ap`77JZbs{gJo3ewCd3Z)3^~&Zw{$H0+5x<!vf2V43zKpW8n%cnXkY|BmOkQqDKg$_{})a-7nugTU(>8^@YXN-BFlpPTQFmoymf&$ZJv8Y7%Vy|Ve_{M?Yu;m-~CA9?0`-O0O9!`RN4r@XtK)-DQxFUe@@I<#M4{aXW^z$fka`awprziweLEoqQH==D;*Nw!_2^bY{ciFEeWvA=Gp`kC{0cK4L$2Gh*%h6P(Gd<bAZRLd~O^})Phw;yguU|*mu_?LcMPX%M^hhHBx-ggNj9dveOXQ{Z&Y>N0ga3&pB_DCze&rtX7r&LjD?baZ%P4(T=rS%b=wWp5aM!k`N2D!O|#Lp(VQ^fNAgxd}~NVJtYgNxamYJKtxF7<3?dmT0%q~Oec{8zI#G2MFmxtd)-I}Cu7VF_y5ieFGCdBdmIySOp;w~y{lUSmDXDp2xJQg7l>jvB}Ju96FjVzFBew^g0?e&vV+%4YuD)T$e9Ab+)%CuUNEaNlygCHx4TIU0zSh4=;&>L|P;KSNa24U%W19qg4C=5hz}Nq9of&BXrcfN#s4T|e^IVQUNL_WV0pL(jeBQ}73h0VM#g0(9L!TU^}kUj=#E@+;>g8hr@HB<6esWB0_OQBSqbmfia;d+XSNhqJed!8=-wU185!;~-&onU@&sOM(I=yGvWtc4tpb-~B7QR&#YX?6~xWl*!jq+gdYfe;FTt?`V=t72?Gv*o_w9Z_$^af|c86_*1t1!x=UlC^)M2Eh_qHBL5U$fI|$U5MbE0{J=;5-to)gzPgk0Cj{lgAHFL5Dz8KCYJVC#636Z)`FEzAnJZn*t+a60^~5{A=|nXayq?)_sPX&*gmZH{AnSI|-f*+`zix2hP7MJ4NgbghiCg^Ziv0@*YN)9S`gLQ<^icmWRsR}vW~TaKkh&`ynJD0=PP++m?VoQS`hNjrrHZ!R=Kc37-L;|uri<nN=GvmWo|UT@E-IuRw*hzp@pEND;=flWAO`AQTP7CS!rEG5C_@2{GtP`V{+mDXF=)N~+~skm|1OWS>@mFDV&yBh$8nZkPw%<cU2|K!uG;duf2GoM+uSSSb=1q(P2AS$@k|Q3hX~lge?9;0anut9y>K%}{?&7ivj{%^>jr}E=SCi&<z7#l9%ttF%hm2ITo0f4a5>r9b86qa=kMMh`?=i_pM4J9P_BEwy3e!s>c3iN)_l6p(Vgn~!*#o{ny?^$>b7x+ei~Mi56vEsY@pdTINa$lyiZ9o4ikFWspucFWK)HIri#C+Cp&m2P()eRe??&>=?mMA|NS2!*`8$"
)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def build_orbit_graph(m: int, p: int):
    assert is_prime(m) and is_prime(p) and m > 2 and p > 2 and m != p and 4 * p <= m + 1
    d, cur = 1, p % m
    while cur != 1:
        cur = (cur * p) % m
        d += 1
    assert 3 <= d <= 6
    H, cur = set(), 1
    for _ in range(d):
        H.add(cur)
        cur = (cur * p) % m
    cid, cosets = {}, []
    for x in range(1, m):
        if x not in cid:
            idx = len(cosets)
            c = sorted((x * h) % m for h in H)
            for y in c:
                cid[y] = idx
            cosets.append(c)
    deleted, raw = {cid[1]}, set()
    for x in range(1, m):
        y = (1 - 2 * x) % m
        if y == 0:
            continue
        u, v = cid[x], cid[y]
        if u == v:
            deleted.add(u)
        else:
            raw.add((u, v) if u < v else (v, u))
    verts = sorted(set(range(len(cosets))) - deleted)
    vmap = {o: i for i, o in enumerate(verts)}
    adj = [set() for _ in range(len(verts))]
    for a, b in raw:
        if a not in deleted and b not in deleted:
            u, v = vmap[a], vmap[b]
            adj[u].add(v)
            adj[v].add(u)
    n = (m - 1) // 2
    rhs = (m + 1) ** n
    four_n = 4 ** n
    k = 1
    while four_n * (p ** (m - 1 - d * k)) > rhs:
        k += 1
    assert four_n * (p ** (m - 1 - d * (k - 1))) > rhs and four_n * (p ** (m - 1 - d * k)) <= rhs
    # Verify both Vosper and Jacobi fail at r = k
    e = (m - 1) // d
    assert k <= (m - d) // (2 * d)
    lhs_j = k * (m + 1) - 2 * e
    rhs_j = (e - k) * (e - 2)
    assert lhs_j <= 0 or lhs_j * lhs_j <= m * rhs_j * rhs_j
    return d, k, len(verts), adj


def main() -> int:
    t0 = time.perf_counter()
    data = json.loads(zlib.decompress(base64.b85decode(PAYLOAD)))
    for m, p, d0, k0, D, W0, items in data:
        d, k, nv, adj = build_orbit_graph(m, p)
        assert d == d0 and k == k0 and isinstance(D, int) and D >= 1
        deg, W = [0] * nv, 0
        counts = {}
        for row in items:
            wt, vs = row[0], row[1:]
            assert isinstance(wt, int) and wt > 0 and len(set(vs)) == len(vs)
            assert all(isinstance(v, int) and 0 <= v < nv for v in vs)
            L = len(vs)
            counts[L] = counts.get(L, 0) + 1
            if L == 1:
                cap = 1
            elif L == 2:
                assert vs[1] in adj[vs[0]]
                cap = 1
            elif L == 3:
                assert vs[1] in adj[vs[0]] and vs[2] in adj[vs[0]] and vs[2] in adj[vs[1]]
                cap = 1
            elif L in (5, 7):
                for i in range(L):
                    assert vs[(i + 1) % L] in adj[vs[i]]
                cap = L // 2
            else:
                raise AssertionError(f"Unsupported subgraph size {L}")
            W += wt * cap
            for v in vs:
                deg[v] += wt
        assert W == W0 and min(deg) >= D and (W // D) < k
        print(
            f"[OG3] PASS ({m}, {p}) d={d} |V|={nv} "
            f"alpha <= floor({W}/{D}) = {W // D} < k = {k} "
            f"(subgraphs={sorted(counts.items())})"
        )
    print(f"ALL [OG3] CERTIFIED PASS in {time.perf_counter() - t0:.3f} s (pure int, zero float64)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
