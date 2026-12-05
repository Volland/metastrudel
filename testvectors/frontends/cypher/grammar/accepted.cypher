MATCH (a) RETURN a
MATCH (a:Person)-[:knows]->(b)<-[r:owner]-(e) WHERE b.age >= 18 RETURN a, e.since ORDER BY a SKIP 1 LIMIT 5
MATCH (a:A:B {k: 1, j: 'x', f: 1.5, b: true, n: -3})-[r:T|U {w: 2}]-(b) RETURN DISTINCT *
MATCH (a)-->(b)<--(c)--(d) RETURN a
MATCH (a) OPTIONAL MATCH (a)-[:t]->(b) RETURN a, b.k AS k
MATCH (a), (b) WHERE (a)-->(b) RETURN a
MATCH (a), (b) WHERE NOT (a)-[:t]->(b) RETURN a
MATCH (a) WHERE (a.x = 1 OR a.y = 2) AND a.z <> 3 RETURN a
MATCH (a) WHERE a.x IS NULL OR a.y IS NOT NULL RETURN a
MATCH (a) WHERE true AND NOT false RETURN a
MATCH (a) WHERE a.t = datetime('2020-01-01T00:00:00Z') RETURN a
MATCH (a) WHERE a.d = duration('P1D') RETURN a
MATCH (a) RETURN a, a.x ORDER BY a.x DESC, a ASC SKIP 2 LIMIT 3
MATCH (a) RETURN a.x AS z ORDER BY z
MATCH (a) RETURN a UNION MATCH (b) RETURN b
MATCH (a) RETURN a UNION ALL MATCH (b) RETURN b;
match (a) return a
MATCH (`my node`) RETURN `my node` // comment
MATCH (a) /* c */ RETURN a
MATCH (p:Person) WHERE NOT p.a = 1 AND p.b = 2 RETURN p
MATCH (p:Person) WHERE p.age > 30 OR p.name = "Alice" RETURN p
MATCH (m:Employee:Person) RETURN m
MATCH (p:Person {name: "Alice"}) RETURN p
MATCH (e)-[r:owner]->(p) RETURN r
MATCH (a)-[r1:knows]-(b)-[r2:knows]-(c) RETURN a, c
MATCH (p)<-[:owner]-(e) RETURN p
MATCH (x) WHERE x.code < 10 RETURN x
MATCH (x)-[r]-(y) WHERE x.a = y.a RETURN x, y.a
MATCH (a) MATCH (a)-[:t]->(b) RETURN b
MATCH (a) WHERE a.s = 'it\'s' RETURN a
